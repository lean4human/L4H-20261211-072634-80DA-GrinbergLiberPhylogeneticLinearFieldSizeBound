import Mathlib

open scoped BigOperators

/-- The score of a subset, using the selected-leaf descendant sets of the edges.
The edge family is indexed, so different edges can have the same descendant set. -/
def phylogeneticScore {X Γ : Type} [DecidableEq X] [AddCommGroup Γ]
    {m : ℕ} (descendants : Fin m → Finset X) (φ : Fin m → ℕ → Γ)
    (s : Finset X) : Γ :=
  ∑ e : Fin m, φ e ((descendants e ∩ s).card)

/-- The leaf-count field-size suggestion of Grinberg and Liber.
Finite laminar indexed families encode rooted-tree edge descendant sets.
For a subset of size k, independence of its columns truncated to k rows
is equivalent to the corresponding prefix minor being nonzero. -/
def wishpool_target_prop : Prop :=
  ∀ (F : Type) [Field F] (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (X : Type) [Fintype X] [DecidableEq X]
    (m : ℕ) (descendants : Fin m → Finset X),
    (∀ e f, descendants e ⊆ descendants f ∨ descendants f ⊆ descendants e ∨
      Disjoint (descendants e) (descendants f)) →
    ∀ (φ : Fin m → ℕ → Γ),
      (∀ (e : Fin m) (j : ℕ), 1 ≤ j → j < (descendants e).card →
        φ e (j - 1) - φ e j ≤ φ e j - φ e (j + 1)) →
      (Fintype.card X : ℕ∞) ≤ ENat.card F →
      ∃ A : Matrix (Fin (Fintype.card X)) X F,
        ∀ (k : ℕ) (hk : k ≤ Fintype.card X) (s : Finset X), s.card = k →
          (LinearIndepOn F (fun x (i : Fin k) => A (Fin.castLE hk i) x)
            (s : Set X) ↔
            ∀ a : Finset X, a.card = s.card →
              phylogeneticScore descendants φ a ≤ phylogeneticScore descendants φ s)
