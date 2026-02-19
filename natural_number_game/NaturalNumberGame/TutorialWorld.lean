import NaturalNumberGame.MyNat
import NaturalNumberGame.Lemmas

open MyNat

example (x q : MyNat) : (37 : MyNat) * x + q = (37 : MyNat) * x + q := by
    rfl

example (x y : MyNat) (h : y = x + 7) : 2 * y = 2 * (x + 7) := by
    rw [h]

example : 2 = succ (succ 0) := by
  rw [two_eq_succ_one]
  rw [one_eq_succ_zero]

example : 2 = succ (succ 0) := by
  rw [← one_eq_succ_zero]
  rw [← two_eq_succ_one]

example (a b c : MyNat) : a + (b + 0) + (c + 0) = a + b + c := by
  repeat rw [add_zero]

example (a b c : MyNat) : a + (b + 0) + (c + 0) = a + b + c := by
  rw [add_zero c]
  rw [add_zero b]

example : (2 : MyNat) + 2 = 4 := by
  rw [four_eq_succ_three]
  rw [three_eq_succ_two]
  rw [two_eq_succ_one]
  rw [one_eq_succ_zero]
  repeat rw [add_succ]
  rw [add_zero]

