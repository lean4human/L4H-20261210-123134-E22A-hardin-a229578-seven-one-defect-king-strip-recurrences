import Mathlib

open scoped BigOperators

private def hardinA229578Lo {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.val, by omega⟩

private def hardinA229578Hi {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.val + 1, by omega⟩

/-- Count monochromatic bonds in the horizontal, vertical and two diagonal directions. -/
def hardinA229578Defects {n k : ℕ} (f : Fin n × Fin k → Fin 4) : ℕ :=
  (∑ i : Fin n, ∑ j : Fin (k - 1),
    if f (i, hardinA229578Lo j) = f (i, hardinA229578Hi j) then 1 else 0) +
  (∑ i : Fin (n - 1), ∑ j : Fin k,
    if f (hardinA229578Lo i, j) = f (hardinA229578Hi i, j) then 1 else 0) +
  (∑ i : Fin (n - 1), ∑ j : Fin (k - 1),
    if f (hardinA229578Lo i, hardinA229578Lo j) =
      f (hardinA229578Hi i, hardinA229578Hi j) then 1 else 0) +
  (∑ i : Fin (n - 1), ∑ j : Fin (k - 1),
    if f (hardinA229578Lo i, hardinA229578Hi j) =
      f (hardinA229578Hi i, hardinA229578Lo j) then 1 else 0)

/-- Every smaller colour must occur earlier in the row-major word. -/
def hardinA229578Canonical {n k : ℕ} (f : Fin n × Fin k → Fin 4) : Prop :=
  let word : Fin (n * k) → Fin 4 := fun i => f (finProdFinEquiv.symm i)
  ∀ i b, b < word i → ∃ j, j < i ∧ word j = b

/-- Count the row-major canonical colourings with one monochromatic bond. -/
noncomputable def hardinA229578Count (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin n × Fin k → Fin 4 =>
    hardinA229578Defects f = 1 ∧ hardinA229578Canonical f).card

/-- The seven empirical column recurrences of OEIS A229578. -/
def wishpool_target_prop : Prop :=
    (∀ n : ℕ, 6 < n → (hardinA229578Count n 1 : ℤ) =
      8*(hardinA229578Count (n-1) 1 : ℤ)-22*(hardinA229578Count (n-2) 1 : ℤ)+
        24*(hardinA229578Count (n-3) 1 : ℤ)-9*(hardinA229578Count (n-4) 1 : ℤ)) ∧
    (∀ n : ℕ, 3 < n → (hardinA229578Count n 2 : ℤ) =
      4*(hardinA229578Count (n-1) 2 : ℤ)-4*(hardinA229578Count (n-2) 2 : ℤ)) ∧
    (∀ n : ℕ, 5 < n → (hardinA229578Count n 3 : ℤ) =
      6*(hardinA229578Count (n-1) 3 : ℤ)-13*(hardinA229578Count (n-2) 3 : ℤ)+
        12*(hardinA229578Count (n-3) 3 : ℤ)-4*(hardinA229578Count (n-4) 3 : ℤ)) ∧
    (∀ n : ℕ, 7 < n → (hardinA229578Count n 4 : ℤ) =
      6*(hardinA229578Count (n-1) 4 : ℤ)-13*(hardinA229578Count (n-2) 4 : ℤ)+
        12*(hardinA229578Count (n-3) 4 : ℤ)-4*(hardinA229578Count (n-4) 4 : ℤ)) ∧
    (∀ n : ℕ, 7 < n → (hardinA229578Count n 5 : ℤ) =
      6*(hardinA229578Count (n-1) 5 : ℤ)-13*(hardinA229578Count (n-2) 5 : ℤ)+
        12*(hardinA229578Count (n-3) 5 : ℤ)-4*(hardinA229578Count (n-4) 5 : ℤ)) ∧
    (∀ n : ℕ, 7 < n → (hardinA229578Count n 6 : ℤ) =
      6*(hardinA229578Count (n-1) 6 : ℤ)-13*(hardinA229578Count (n-2) 6 : ℤ)+
        12*(hardinA229578Count (n-3) 6 : ℤ)-4*(hardinA229578Count (n-4) 6 : ℤ)) ∧
    (∀ n : ℕ, 7 < n → (hardinA229578Count n 7 : ℤ) =
      6*(hardinA229578Count (n-1) 7 : ℤ)-13*(hardinA229578Count (n-2) 7 : ℤ)+
        12*(hardinA229578Count (n-3) 7 : ℤ)-4*(hardinA229578Count (n-4) 7 : ℤ))
