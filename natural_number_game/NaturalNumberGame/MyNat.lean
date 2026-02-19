inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr

open MyNat 

def nat_to_mynat(n: Nat) : MyNat :=
  match n with
  | Nat.zero => MyNat.zero
  | Nat.succ n' => MyNat.succ (nat_to_mynat n')

instance : OfNat MyNat n where
  ofNat := nat_to_mynat n 

def add (m: MyNat) (n: MyNat) : MyNat :=
  match n with
  | zero => m
  | succ n' => succ (add m n') -- n' is n - 1

def mul (m: MyNat) (n: MyNat) : MyNat :=
  match n with
  | zero => zero
  | succ zero => m
  | succ n' => add m (mul m n') -- n' is n - 1

instance : Add MyNat where
  add := add

instance : Mul MyNat where
  mul := mul

