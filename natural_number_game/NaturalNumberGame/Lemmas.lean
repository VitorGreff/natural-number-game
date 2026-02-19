import NaturalNumberGame.MyNat

open MyNat

-- Predefined lemmas provided by the game
theorem one_eq_succ_zero : 1 = succ 0 := rfl
theorem two_eq_succ_one : 2 = succ 1 := rfl
theorem three_eq_succ_two : 3 = succ 2 := rfl
theorem four_eq_succ_three : 4 = succ 3 := rfl

-- Proven lemmas throughout the game
theorem add_zero (n : MyNat) : n + 0 = n := rfl
theorem add_zero2 (n : MyNat) : n + zero = n := rfl
theorem add_succ (a d : MyNat) : a + succ d = succ (a + d) := rfl

theorem succ_eq_add_one n : succ n = n + 1 := by
  rw [one_eq_succ_zero]
  rw [add_succ]
  rw [add_zero]

theorem zero_add (n : MyNat) : 0 + n = n := by
  induction n with 
  | zero => 
    rfl
  | succ n' hypo =>
    rw [add_succ]
    rw [hypo]

theorem zero_add2 (n : MyNat) : zero + n = n := by
  induction n with 
  | zero => 
    rfl
  | succ n' hypo =>
    rw [add_succ]
    rw [hypo]

theorem succ_add (a b :MyNat) : succ a + b = succ (a + b) := by
  induction b with
  | zero =>
    repeat rw [add_zero2]
  | succ b' hypo =>
    repeat rw [add_succ]
    rw [hypo]

theorem add_comm (a b : MyNat) : a + b = b + a := by 
  induction b with
  | zero =>
    rw [add_zero2]
    rw [zero_add2]
  | succ b' hypo =>
    rw [add_succ]
    rw [succ_add]
    rw [hypo]

theorem add_assoc (a b c : MyNat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero =>
    repeat rw [add_zero2]
  | succ c' hypo =>
    repeat rw [add_succ]
    rw [hypo]

theorem add_right_comm (a b c : MyNat) : a + b + c = a + c + b := by
  repeat rw [add_assoc]
  rw [add_comm b]
