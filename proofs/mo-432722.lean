import OMAStatements.S_mo_432722
import Mathlib
open OMA.S_mo_432722

theorem OMA.solution : type_of% @OMA.S_mo_432722.main := by
  have h1 : doubleTransposition ≠ 1 := by unfold doubleTransposition; decide
  have h2 : doubleTransposition * doubleTransposition = 1 := by unfold doubleTransposition; decide
  have h3 : orderOf doubleTransposition = 2 := by
    refine orderOf_eq_prime ?_ h1
    rwa [pow_two]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold doubleTransposition
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    norm_num
  · rw [Nat.card_zpowers, h3]
