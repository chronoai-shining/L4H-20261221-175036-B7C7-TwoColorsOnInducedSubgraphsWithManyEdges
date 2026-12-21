import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

def edgesInside {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :=
  E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 0 < m →
    ∀ E : Finset (Fin (2 * m - 1) × Fin (2 * m - 1)),
      (∀ e ∈ E, e.1 < e.2) →
      ∃ c : Fin (2 * m - 1) × Fin (2 * m - 1) → Bool,
        ∀ S : Finset (Fin (2 * m - 1)), m ≤ (edgesInside E S).card →
          ∃ e ∈ edgesInside E S, ∃ f ∈ edgesInside E S, c e ≠ c f
