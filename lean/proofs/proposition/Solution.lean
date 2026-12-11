-- trureturing-ref: e9f306d23b3c52f8cd5108ce0dcfc77de5d68c38
import Target
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.LinearFieldSizeRefutation

open scoped BigOperators
open D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.ThreeBlockRank39Obstruction
open D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.LinearFieldSizeRefutation (incomingScore)

private theorem linearBound_loss (k : ℕ) :
    incomingScore k - incomingScore (k + 1) = if k < 14 then 0 else 1 := by
  unfold incomingScore
  split
  · rename_i hk
    rw [min_eq_left (by omega : k ≤ 14), min_eq_left (by omega : k + 1 ≤ 14)]
    omega
  · rename_i hk
    rw [min_eq_right (by omega : 14 ≤ k), min_eq_right (by omega : 14 ≤ k + 1)]
    omega

private theorem linearBound_nonpos (k : ℕ) : incomingScore k ≤ 0 := by
  unfold incomingScore
  have hm : min k 14 ≤ k := min_le_left _ _
  omega

private theorem linearBound_zero_iff (k : ℕ) :
    incomingScore k = 0 ↔ k ≤ 14 := by
  unfold incomingScore
  by_cases hk : k ≤ 14
  · simp [min_eq_left hk, hk]
  · rw [min_eq_right (by omega : 14 ≤ k)]
    omega

private def linearBound_score (S : Finset Coord) : ℤ :=
  phylogeneticScore block (fun _ => incomingScore) S

private theorem linearBound_score_nonpos (S : Finset Coord) :
    linearBound_score S ≤ 0 := by
  unfold linearBound_score phylogeneticScore
  exact Finset.sum_nonpos fun i _ => linearBound_nonpos _

private theorem linearBound_score_zero_iff (S : Finset Coord) :
    linearBound_score S = 0 ↔ Capped S := by
  unfold linearBound_score phylogeneticScore
  have hterm (i : Group) (hi : i ∈ (Finset.univ : Finset Group)) :
      incomingScore ((block i ∩ S).card) ≤ 0 := linearBound_nonpos _
  rw [Finset.sum_eq_zero_iff_of_nonpos hterm]
  constructor
  · intro h i
    exact (linearBound_zero_iff _).mp (h i (Finset.mem_univ i))
  · intro h i _
    exact (linearBound_zero_iff _).mpr (h i)

private def linearBound_balanced : Finset Coord :=
  Finset.univ.filter fun c => c.2.val < 13

private theorem linearBound_balanced_card : linearBound_balanced.card = 39 := by
  decide

private theorem linearBound_balanced_cap : Capped linearBound_balanced := by
  unfold Capped
  decide

private theorem linearBound_max_iff (S : Finset Coord) (hS : S.card = 39) :
    (∀ T : Finset Coord, T.card = S.card →
      linearBound_score T ≤ linearBound_score S) ↔ Capped S := by
  constructor
  · intro h
    have hge := h linearBound_balanced (linearBound_balanced_card.trans hS.symm)
    rw [(linearBound_score_zero_iff _).mpr linearBound_balanced_cap] at hge
    exact (linearBound_score_zero_iff _).mp
      (le_antisymm (linearBound_score_nonpos S) hge)
  · intro h T _
    rw [(linearBound_score_zero_iff _).mpr h]
    exact linearBound_score_nonpos T

private theorem linearBound_laminar :
    ∀ i j : Fin 3, block i ⊆ block j ∨ block j ⊆ block i ∨
      Disjoint (block i) (block j) := by
  intro i j
  by_cases hij : i = j
  · subst j
    exact Or.inl (fun _ h => h)
  · right
    right
    refine Finset.disjoint_left.mpr ?_
    intro c hi hj
    exact hij ((mem_block.mp hi).symm.trans (mem_block.mp hj))

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

/-- Reduction to the pinned three-block rank-39 obstruction over the field
of order 47. The three descendant sets are its three disjoint blocks. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hsize : (Fintype.card Coord : ℕ∞) ≤ ENat.card (ZMod 47) := by
    rw [ENat.card_eq_coe_fintype_card, ZMod.card]
    decide
  have hconcave : ∀ (e : Fin 3) (j : ℕ), 1 ≤ j → j < (block e).card →
      incomingScore (j - 1) - incomingScore j ≤ incomingScore j - incomingScore (j + 1) := by
    intro e j hj _
    have heq : j - 1 + 1 = j := by omega
    have hl := linearBound_loss (j - 1)
    rw [heq] at hl
    rw [hl, linearBound_loss j]
    split <;> split <;> omega
  obtain ⟨A, hA⟩ :=
    h (ZMod 47) ℤ Coord 3 block linearBound_laminar
      (fun _ => incomingScore) hconcave hsize
  have h39 : 39 ≤ Fintype.card Coord := by decide
  let G : Generator := A.submatrix (Fin.castLE h39) id
  apply rank39Obstruction G
  intro S hS
  change LinearIndepOn (ZMod 47)
    (fun x (i : Fin 39) => A (Fin.castLE h39 i) x) (S : Set Coord) ↔ Capped S
  exact (hA 39 h39 S hS).trans (linearBound_max_iff S hS)
