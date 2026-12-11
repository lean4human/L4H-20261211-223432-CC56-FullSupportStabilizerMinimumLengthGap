import Mathlib

def wishpool_target_prop : Prop :=
  let Label := ZMod 2 × ZMod 2
  let eligible (k n : ℕ) (C : AddSubgroup (Fin n → Label)) : Prop :=
    Nat.card C = 2 ^ k ∧
    (∀ i : Fin n, ∃ u : C, (u : Fin n → Label) i ≠ 0) ∧
    (∀ u v : C,
      (Finset.univ : Finset (Fin n)).sum (fun i =>
        ((u : Fin n → Label) i).1 * ((v : Fin n → Label) i).2 -
        ((v : Fin n → Label) i).1 * ((u : Fin n → Label) i).2) = 0)
  let weight (n : ℕ) (u : Fin n → Label) : ℕ :=
    ((Finset.univ : Finset (Fin n)).filter (fun i => u i ≠ 0)).card
  let preservesWeight (n : ℕ) (C D : AddSubgroup (Fin n → Label)) (f : C ≃+ D) : Prop :=
    ∀ u : C, weight n (f u : Fin n → Label) = weight n (u : Fin n → Label)
  let monomial (n : ℕ) (π : Equiv.Perm (Fin n)) (τ : Fin n → (Label ≃+ Label))
      (u : Fin n → Label) : Fin n → Label :=
    fun i => τ i (u (π.symm i))
  let isometryCounterexample (k n : ℕ) : Prop :=
    ∃ (C D : AddSubgroup (Fin n → Label)) (f : C ≃+ D),
      eligible k n C ∧ eligible k n D ∧ preservesWeight n C D f ∧
        ¬ (∃ (π : Equiv.Perm (Fin n)) (τ : Fin n → (Label ≃+ Label)),
          ∀ u : C, monomial n π τ (u : Fin n → Label) = (f u : Fin n → Label))
  let inequivalentPair (k n : ℕ) : Prop :=
    ∃ (C D : AddSubgroup (Fin n → Label)) (f : C ≃+ D),
      eligible k n C ∧ eligible k n D ∧ preservesWeight n C D f ∧
        ¬ (∃ (π : Equiv.Perm (Fin n)) (τ : Fin n → (Label ≃+ Label)),
          Set.image (monomial n π τ) (C : Set (Fin n → Label)) = (D : Set (Fin n → Label)))
  ∀ k : ℕ, 4 ≤ k →
    ∃ a b : ℕ,
      IsLeast {n : ℕ | 0 < n ∧ isometryCounterexample k n} a ∧
      IsLeast {n : ℕ | 0 < n ∧ inequivalentPair k n} b ∧
      a < b
