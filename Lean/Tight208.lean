import Residual208
namespace Residual208
open ColorPair207
/-- One orientation of the rows of balanced5.tsv. Repetition encodes mass. -/
def half : List Outcome :=
  [(165,330),(165,330),(165,1034),(165,1034),(165,1034),(165,1034),(165,1034),(165,594),
   (165,594),(165,1042),(165,1042),(165,1042),(165,1042),(165,1042),(165,834),(165,834),
   (297,594),(297,594),(297,1042),(297,1042),(297,1042),(297,1042),(297,1042),(297,578),
   (297,578),(161,330),(161,330),(417,1034),(417,594),(417,594),(165,328),(165,328),
   (165,592),(165,592),(297,660),(297,660),(297,1044),(297,1044),(297,1044),(297,1044),
   (297,1044),(297,644),(297,644),(417,1044),(289,660),(289,660),(297,720),(297,720),
   (330,1029),(330,1029),(330,1029),(330,1029),(330,1029),(594,1029),(594,1029),(594,1029),
   (594,1029),(594,1029),(594,1033),(594,1033),(594,1033),(594,1033),(594,1033),(834,1033),
   (660,1033),(660,1033),(660,1033),(660,1033),(660,1033),(676,1033),(360,1029),(720,1029),
   (992,1029),(992,1029),(992,1029),(992,1029),(992,1033),(992,1033),(992,1033),(992,1033),
   (330,660),(330,660),(330,1044),(330,1044),(330,1044),(330,1044),(330,1044),(330,676),
   (330,676),(322,660),(322,660),(834,1044),(330,656),(330,656),(660,1034),(660,1034),
   (660,1034),(660,1034),(660,1034),(164,594),(164,594),(676,1042),(360,1042),(296,594),
   (296,594),(720,1034),(992,1034),(992,1034),(992,1034),(992,1034),(992,1042),(992,1042),
   (992,1042),(992,1042),(360,660),(360,660),(992,1044),(992,1044),(992,1044),(992,1044)]

def table : List Outcome := half ++ half.map swap

theorem sameLaw : (table.map Prod.fst).Perm (table.map Prod.snd) := by
  simpa [table, List.map_append, List.map_map, swap, Function.comp_def] using
    (List.perm_append_comm (l₁ := half.map Prod.fst) (l₂ := half.map Prod.snd))

set_option maxHeartbeats 3000000 in
theorem valid240 : ∀ p ∈ table, goodPair p = true :=
  List.all_eq_true.mp (by decide +kernel : table.all goodPair = true)

set_option maxHeartbeats 3000000 in
theorem balanced : table.length = 240 ∧ ∀ v : Fin 11,
    (table.filter (fun p => p.1.testBit v.val)).length = 80 ∧
    (table.filter (fun p => p.2.testBit v.val)).length = 80 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem flat : ∀ e ∈ edges, count defect table e = 12 := by
  have h : edges.all (fun e => decide (count defect table e = 12)) = true := by
    decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

theorem exact_peak :
    (∀ xs : List Outcome, ∀ cap, (∀ p ∈ xs, goodPair p = true) →
      (∀ e ∈ edges, count defect xs e ≤ cap) → xs.length ≤ 20 * cap) ∧
    table.length = 240 ∧ (∀ p ∈ table, goodPair p = true) ∧
    (table.map Prod.fst).Perm (table.map Prod.snd) ∧
    (∀ v : Fin 11, (table.filter (fun p => p.1.testBit v.val)).length = 80 ∧
      (table.filter (fun p => p.2.testBit v.val)).length = 80) ∧
    ∀ e ∈ edges, count defect table e = 12 :=
  ⟨any_table, balanced.1, valid240, sameLaw, balanced.2, flat⟩
end Residual208
