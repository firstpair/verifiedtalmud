import VerifiedTalmud.Catalog

namespace Talmud.BirdSignRedundancy
open Catalog
set_option autoImplicit false

def rule (k : Nat) (a o : Prop) := ((1≤k → a) ∧ (2≤k → o))

theorem nest (k : Nat) (a o : Prop) (x : rule k a o) (h : ¬a) : k=0 ∧ rule k False False := by
  unfold rule at *
  grind

theorem limit (k : Nat) (a o : Prop) (x : rule k a o) (y : ¬o) : k≤1 ∧ (rule 1 True False) := by
  unfold rule at *
  grind

end Talmud.BirdSignRedundancy
