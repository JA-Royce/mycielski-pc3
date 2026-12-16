import Weight209
namespace Balance209
open Boxes209
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 16384
abbrev Row := Nat → Fin 3
def blank (f : Row) (i : Nat) : Nat := if f i = 0 then 1 else 0
def legal (E : List Edge) (f : Row) : Prop := ∀ e ∈ E, f e.1 = f e.2.1 → f e.1 = 0
def bits (x y : Bool) : Tag := if x then if y then 3 else 1 else if y then 2 else 0
def seen (f : Row) (l : List Nat) (c : Fin 3) := l.any fun i => f i == c
def tag (f : Row) (l : List Nat) : Tag := bits (seen f l 1) (seen f l 2)

theorem topMiss : ∀ x y : Tag, miss 3 y ≤ miss x y := by decide
theorem oneStep {f : Row} (h : legal E214 f) (i : Nat) (l r : List Nat)
    (hi : i ∈ l) (adj : ∀ j ∈ r, ∃ e ∈ E214, e.1 = i ∧ e.2.1 = j) :
    miss (tag f l) (tag f r) ≤ blank f i := by
  have tr : seen f l (f i) = true := List.any_eq_true.mpr ⟨i,hi,by simp⟩
  by_cases z : f i = 0
  · simp only [blank,z,ite_true]; unfold miss; split <;> decide
  have fl : seen f r (f i) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp ht
    obtain ⟨e,he,u,v⟩ := adj j hj
    apply z
    have hh := h _ he
    rw [u,v] at hh
    exact hh (eq_of_beq eq).symm
  have pick : f i = 0 ∨ f i = 1 ∨ f i = 2 :=
    (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) _
  have small : ∀ x y w u : Bool,
      ((x = true ∧ w = false) ∨ (y = true ∧ u = false)) → miss (bits x y) (bits w u) = 0 := by decide
  have drop : miss (tag f l) (tag f r) = 0 := by
    apply small
    rcases pick with e|e|e
    · exact (z e).elim
    · rw [e] at tr fl;exact Or.inl ⟨tr,fl⟩
    · rw [e] at tr fl;exact Or.inr ⟨tr,fl⟩
  rw [drop];exact Nat.zero_le _

def fl (f : Row) := forced (tag f b0.2) (tag f b1.2) (tag f b2.2) (tag f b3.2) (tag f b4.2) (tag f b5.2) (tag f b6.2)
theorem dominates {f : Row} (h : legal E214 f) (i) (hi : i ∈ V214) : fl f i ≤ blank f i := by
  simp only [V214,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Nat.le_trans (topMiss _ _) (oneStep h 0 [0] b0.2 (by decide +kernel) (by decide +kernel))
  · exact oneStep h 6 b0.2 b1.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 7 b0.2 b2.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 8 b0.2 b3.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 9 b0.2 b4.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 12 b1.2 b2.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 13 b1.2 b3.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 14 b1.2 b4.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 18 b2.2 b3.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 19 b2.2 b4.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 20 b2.2 b5.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 21 b2.2 b6.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 23 b3.2 b4.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 24 b3.2 b5.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 25 b3.2 b6.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 27 b4.2 b5.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 28 b4.2 b6.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 30 b5.2 b6.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 32 b6.2 [] (by decide +kernel) (by decide +kernel)

theorem mapMon {α : Type} (U : List α) (p q : α → Nat) (h : ∀ i ∈ U, p i ≤ q i) :
    (U.map p).sum ≤ (U.map q).sum := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem weight {f : Row} (h : legal E214 f) : 12 ≤ score (blank f) := by
  have idx : ∀ i ∈ vlist, i ∈ V214 := by decide +kernel
  have eidx : ∀ e ∈ elist, e.1 ∈ V214 ∧ e.2 ∈ V214 := by decide +kernel
  have h1 : 12 ≤ score (fl f) := localBound .. 
  refine Nat.le_trans h1 (Nat.add_le_add (mapMon _ _ _ ?_) (mapMon _ _ _ ?_))
  · exact fun i hi => dominates h i (idx i hi)
  · exact fun t ht => Nat.mul_le_mul (dominates h t.1 (eidx t ht).1) (dominates h t.2 (eidx t ht).2)

def count (T : List Row) (i : Nat) := (T.map fun f => blank f i).sum
def faults (T : List Row) (e : Nat × Nat) :=
  (T.map fun f => blank f e.1 * blank f e.2).sum

theorem swapSum {α β : Type} (U : List α) (T : List β) (p : α → β → Nat) :
    (U.map fun i => (T.map (p i)).sum).sum =
    (T.map fun f => (U.map fun i => p i f).sum).sum := by
  induction U with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction T with
    | nil => rfl
    | cons x l ih => rw [List.map_cons,List.sum_cons,Nat.zero_add];exact ih
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    clear ih
    induction T with
    | nil => simp
    | cons x t ht => simp only [List.map_cons,List.sum_cons];omega

theorem total (T : List Row) (valid : ∀ f ∈ T, legal E214 f) :
    12*T.length ≤ (vlist.map (count T)).sum + (elist.map (faults T)).sum := by
  unfold count faults
  rw [swapSum vlist T (fun i f => blank f i),
    swapSum elist T (fun e f => blank f e.1*blank f e.2)]
  induction T with
  | nil => simp
  | cons t l ih =>
    have hh := weight (valid t (by simp))
    change 12 ≤ (vlist.map fun i => blank t i).sum + (elist.map fun i => blank t i.1 * blank t i.2).sum at hh
    have u := ih (fun f hf => valid f (by simp [hf]))
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

theorem cap {α : Type} (U : List α) (p : α → Nat) (d : Nat) (h : ∀ i ∈ U, p i ≤ d) :
    (U.map p).sum ≤ U.length*d := by
  induction U with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih (fun x hx => h x (by simp [hx]))
    have := h i (by simp)
    omega

/-- Every uniform table with residual mass 1/3 per vertex.
    No symmetry in the two other colors is needed for the lower bound. -/
theorem rate (T : List Row) (d : Nat) (valid : ∀ f ∈ T, legal E214 f)
    (fair : ∀ i ∈ V214, 3 * count T i = T.length)
    (maxedge : ∀ e ∈ E214, faults T (e.1,e.2.1) ≤ d) : T.length ≤ 30*d := by
  have idx : ∀ i ∈ vlist, i ∈ V214 := by decide +kernel
  have ei : ∀ p ∈ elist, ∃ e ∈ E214, (e.1,e.2.1) = p := by decide +kernel
  have h := total T valid
  have u := cap vlist (count T) (T.length/3) (fun i hi => by have := fair i (idx i hi);omega)
  have v := cap elist (faults T) d (by
    intro p hp;obtain ⟨e,he,rfl⟩ := ei p hp; exact maxedge e he)
  rw [show vlist.length = 34 by rfl] at u
  rw [show elist.length = 20 by rfl] at v
  omega

theorem rateFull (T : List Row) (d : Nat) (valid : ∀ f ∈ T, legal E771 f)
    (fair : ∀ i ∈ V771, 3 * count T i = T.length)
    (maxedge : ∀ e ∈ E771, faults T (e.1,e.2.1) ≤ d) : T.length ≤ 30*d := by
  have si : ∀ i ∈ V214, i ∈ V771 := by decide +kernel
  have se : ∀ e ∈ E214, e ∈ E771 := by decide +kernel
  exact rate T d (fun f hf e he => valid f hf e (se e he)) (fun i hi => fair i (si i hi))
    (fun e he => maxedge e (se e he))
end Balance209
