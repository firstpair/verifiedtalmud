import VerifiedTalmud.Catalog

namespace Talmud.OathRetrospect
open Catalog
set_option autoImplicit false

def vain (p : Person) (aware : Nat) := p = «ulla» ∧ 3 ≤ aware
def falseOnly (p : Person) (aware : Nat) := p = «rava» ∧ aware < 3

theorem single (n : Nat) : (falseOnly «rava» n ∧ vain «ulla» (n+1)) ↔ n=2 := by
  have distinct : «ulla» ≠ «rava» := by decide
  unfold vain falseOnly at *
  grind

theorem overlap (a b common : Nat) (x : common ≤ a) (y : common ≤ b)
    (h : falseOnly «rava» a) (k : falseOnly «rava» b) :
    vain «ulla» (a+b-common) ↔ common < a ∧ common < b ∧ 3+common ≤ a+b ∧ common ≤ 1 := by
  have distinct : «ulla» ≠ «rava» := by decide
  unfold vain falseOnly at *
  grind

end Talmud.OathRetrospect
