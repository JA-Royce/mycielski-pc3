import Std
/-! Seven complete bipartite subgraphs. Direct verification on ordinary
signed clauses. Numbering of vertices starts at zero, variables at one. -/
namespace Boxes209
abbrev Color := Fin 3
abbrev Mask := Bool × Bool × Bool
def get (m : Mask) (c : Color) : Bool :=
  if c.val = 0 then m.1 else if c.val = 1 then m.2.1 else m.2.2

def masks : List Mask :=
  [(true,false,false),(false,true,false),(false,false,true),
   (false,true,true),(true,false,true),(true,true,false)]

abbrev sep (a b : Mask) := ∃ c : Color, get a c = true ∧ get b c = false
abbrev triple (a b c : Mask) := sep a b ∧ sep a c ∧ sep b c
abbrev to3 (p a b c : Mask) := sep p a ∧ sep p b ∧ sep p c
abbrev from3 (p a b c : Mask) := sep a p ∧ sep b p ∧ sep c p
abbrev pre (a b c : Mask) :=
  ∃ x ∈ masks, to3 x a b c ∧ ∃ y ∈ masks, to3 y a b c ∧ sep x y
abbrev post (a b c : Mask) :=
  ∃ x ∈ masks, from3 x a b c ∧ ∃ y ∈ masks, from3 y a b c ∧ sep x y

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
/-- Join over the three common palettes. Only 6^3 separator states. -/
theorem impossible : ∀ a ∈ masks, ∀ b ∈ masks, ∀ c ∈ masks,
    ¬ (triple a b c ∧ pre a b c ∧ post a b c) := by
  decide +kernel

abbrev Box := List Nat × List Nat
abbrev Cross (A B : Box) := ∃ x ∈ A.2, x ∈ B.1
abbrev Edge := Nat × Nat × Nat × Nat
abbrev Good (V : List Nat) (E : List Edge) (b : Box) :=
  b.1 ≠ [] ∧ b.2 ≠ [] ∧ (∀ i ∈ b.1, i ∈ V) ∧ (∀ j ∈ b.2, j ∈ V) ∧
  ∀ i ∈ b.1, ∀ j ∈ b.2, ∃ e ∈ E, e.1 = i ∧ e.2.1 = j

def pal (f : Nat → Color) (b : Box) : Mask :=
  (b.2.any (fun i => f i == 0), b.2.any (fun i => f i == 1), b.2.any (fun i => f i == 2))

theorem appear (f : Nat → Color) (b : Box) (c : Color) :
    get (pal f b) c = true ↔ ∃ i ∈ b.2, f i = c := by
  have h := (show ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2 by decide) c
  rcases h with rfl|rfl|rfl <;> simp [get,pal,List.any_eq_true]

variable {V : List Nat} {E : List Edge} {f : Nat → Color}
abbrev Proper (E : List Edge) (f : Nat → Color) :=
  ∀ e ∈ E, f e.1 ≠ f e.2.1

theorem absent (pr : Proper E f) {b : Box} (g : Good V E b) (i) (hi : i ∈ b.1) :
    get (pal f b) (f i) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,hj,e⟩ := (appear f b (f i)).mp h
  obtain ⟨a,ha,u,v⟩ := g.2.2.2.2 i hi j hj
  apply pr a ha
  rw [u,v,e]

theorem goodMask (pr : Proper E f) {b : Box} (g : Good V E b) : pal f b ∈ masks := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ g.1
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ g.2.1
  have table : ∀ (m : Mask) (u v : Color), get m u = false → get m v = true → m ∈ masks := by
    rintro ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide
  exact table _ _ (f j) (absent pr g i hi) ((appear ..).mpr ⟨j,hj,rfl⟩)

theorem crosses (pr : Proper E f) {a b : Box} (g : Good V E b) (w : Cross a b) :
    sep (pal f a) (pal f b) := by
  obtain ⟨i,hj,hi⟩ := w
  exact ⟨f i,(appear ..).mpr ⟨i,hj,rfl⟩,absent pr g i hi⟩

/-- A signed literal is indexed by its positive variable number and its polarity. -/
abbrev Lit := Nat × Bool
abbrev CNF := List (List Lit)
abbrev Val := Nat → Bool
def Sat (s : Val) (A : CNF) : Prop :=
  ∀ c ∈ A, (c.any fun t => s t.1 == t.2) = true

def pin (x y : Nat) : List Lit := [(x,true),(y,true)]
def gate (full : Bool) (a b d : Nat) : CNF :=
  [[(a,true),(b,true),(d,false)]] ++
  (if full then [[(a,true),(b,false),(d,true)],[(a,false),(b,true),(d,true)]] else []) ++
  [[(a,false),(b,false),(d,false)]]
def x (i : Nat) := 2*i+1
def y (i : Nat) := 2*i+2
def block (full : Bool) (e : Edge) : CNF :=
  gate full (x e.1) (x e.2.1) e.2.2.1 ++
  gate full (y e.1) (y e.2.1) e.2.2.2 ++ [pin e.2.2.1 e.2.2.2]
def build (full : Bool) (U : List Nat) (A : List Edge) : CNF :=
  U.map (fun i => pin (x i) (y i)) ++ A.flatMap (block full)
def signed (A : CNF) : List (List Int) :=
  A.map (fun c => c.map (fun l => if l.2 then Int.ofNat l.1 else -Int.ofNat l.1))
def color (a b : Bool) : Color := if a then if b then 2 else 1 else 0
def paint (s : Val) (i : Nat) := color (s (x i)) (s (y i))

theorem pinOK (s : Val) (a b : Nat) {A : CNF} (h : Sat s A) (t : pin a b ∈ A) :
    (s a || s b) = true := by simpa [pin] using h _ t

theorem gateOK (s : Val) (a b d : Nat) (full : Bool) (h : Sat s (gate full a b d)) :
    s a = s b → s d = false := by
  have h₁ := h [(a,true),(b,true),(d,false)] (by simp [gate])
  have h₂ := h [(a,false),(b,false),(d,false)] (by simp [gate])
  cases h3 : s a <;> cases h4 : s b <;> cases h5 : s d <;> simp_all

theorem projection {s : Val} {full : Bool} (h : Sat s (build full V E))
    (valid : ∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V) : Proper E (paint s) := by
  have pv (i) (hi : i ∈ V) : (s (x i) || s (y i)) = true :=
    pinOK s _ _ h (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
  intro e he
  have be : Sat s (block full e) := fun c hc =>
    h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,hc⟩))
  have gx := gateOK s (x e.1) (x e.2.1) e.2.2.1 full (fun c hc =>
    be c (List.mem_append_left _ (List.mem_append_left _ hc)))
  have gy := gateOK s (y e.1) (y e.2.1) e.2.2.2 full (fun c hc =>
    be c (List.mem_append_left _ (List.mem_append_right _ hc)))
  have pd := pinOK s e.2.2.1 e.2.2.2 be (by simp [block])
  have small : ∀ a b c d u v : Bool,
      (a || b) = true → (c || d) = true → (u || v) = true →
      (a = c → u = false) → (b = d → v = false) → color a b ≠ color c d := by decide
  exact small _ _ _ _ _ _ (pv _ (valid e he).1) (pv _ (valid e he).2) pd gx gy

end Boxes209
