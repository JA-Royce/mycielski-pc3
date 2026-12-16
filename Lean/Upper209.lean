import Lower209
namespace Balance209
open Boxes209
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 16384
set_option Elab.async false

def packed : List Nat := [1748159077753035,
  3808890358269849,
  2051666978623347,
  3805974518993898,
  3503091724277064,
  4533725257756521,
  3805246169008053,
  4636433826879558,
  3507201869892027,
  2058634078188522,
  1753276657316051,
  1650981761397101,
  4636371222301124,
  3683185517375192,
  106757400942182,
  2054295831407339,
  1749957628167263,
  4550548291405517,
  3504819566202692,
  1696695723481487,
  854024397908738,
  3502068623460887,
  1029223595804567,
  1936866242925680,
  1022822623319000,
  1750122049635887,
  3809033313186749,
  4686165300535781,
  3622243610666408,
  1860644774560985]
def entry (a i : Nat) : Fin 3 := ⟨a / 3^i % 3,Nat.mod_lt _ (by decide)⟩
def swap (c : Fin 3) : Fin 3 := if c = 0 then 0 else if c = 1 then 2 else 1
def flip (r : Row) : Row := fun i => swap (r i)
def seed : List Row := packed.map entry
def tab : List Row := seed ++ seed.map flip

theorem symmetric : tab.map flip = seed.map flip ++ seed := by
  have twice : flip ∘ flip = id := by
    funext r i
    exact (show ∀ c, swap (swap c) = c by decide) (r i)
  rw [tab,List.map_append,List.map_map,twice,List.map_id]

theorem size : tab.length = 60 := by decide +kernel

theorem tableLegal : ∀ f ∈ tab, legal E771 f := by
  unfold legal
  decide +kernel
theorem tableFair : ∀ i ∈ V771, 3 * count tab i = tab.length := by decide +kernel
theorem tableEdge : ∀ e ∈ E771, faults tab (e.1,e.2.1) ≤ 2 := by decide +kernel

theorem tableCore : (∀ f ∈ tab, legal E214 f) ∧ (∀ i ∈ V214, 3 * count tab i = tab.length) ∧
    ∀ e ∈ E214, faults tab (e.1,e.2.1) ≤ 2 := by
  have si : ∀ i ∈ V214, i ∈ V771 := by decide +kernel
  have se : ∀ e ∈ E214, e ∈ E771 := by decide +kernel
  exact ⟨fun f hf e he => tableLegal f hf e (se e he),
    fun i hi => tableFair i (si i hi), fun e he => tableEdge e (se e he)⟩

theorem tight : ∃ e ∈ E214, faults tab (e.1,e.2.1) = 2 := by
  apply Classical.byContradiction
  intro h
  have hh : ∀ e ∈ E214, faults tab (e.1,e.2.1) ≤ 1 := by
    intro e he
    have ne : faults tab (e.1,e.2.1) ≠ 2 := fun eq => h ⟨e,he,eq⟩
    have := tableCore.2.2 e he; omega
  have := rate tab 1 tableCore.1 tableCore.2.1 hh
  rw [size] at this;omega
end Balance209
