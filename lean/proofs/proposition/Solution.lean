-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229578

open D5.S3.StatisticalMechanics.Potts.KingDefects
open scoped BigOperators

private theorem hardinA229578_monoCard_eq {n k : ℕ} (f : Fin n × Fin k → Fin 4) :
    (Finset.univ.filter (KingGrid.mono f)).card = hardinA229578Defects f := by
  calc
    _ = ∑ e : KingGrid.Edge n k, (if KingGrid.mono f e then 1 else 0 : ℕ) := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [KingGrid.sum_edges]
      rfl

private theorem hardinA229578_count_eq (n k : ℕ) :
    hardinA229578Count n k = KingGrid.T n k := by
  unfold hardinA229578Count KingGrid.T
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  funext f
  have hcanonical : hardinA229578Canonical f ↔ KingGrid.normal f := Iff.rfl
  rw [KingGrid.OneDefect, hardinA229578_monoCard_eq f, hcanonical]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, hardinA229578_count_eq] using HardinA229578.result
