-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229578

open D5.S3.StatisticalMechanics.Potts.KingDefects
open scoped BigOperators

private theorem hardinA229578_monoCard_eq {n k : ℕ} (f : Fin n × Fin k → Fin 4) :
    (Finset.univ.filter (KingGrid.mono f)).card = hardinA229578Defects f := by
  calc
    _ = ∑ e : KingGrid.Edge n k, (if KingGrid.mono f e then 1 else 0 : ℕ) := by
      rw [← Finset.sum_filter] <;> simp
    _ = _ := by
      rw [KingGrid.sum_edges] <;> rfl

private theorem hardinA229578_count_eq (n k : ℕ) :
    hardinA229578Count n k = KingGrid.T n k := by
  classical
  unfold hardinA229578Count KingGrid.T
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  have hcanonical : hardinA229578Canonical f ↔ KingGrid.normal f := Iff.rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcanonical,
    KingGrid.OneDefect, Set.mem_setOf_eq, hardinA229578_monoCard_eq f]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, hardinA229578_count_eq] using HardinA229578.result
