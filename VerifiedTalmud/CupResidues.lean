import VerifiedTalmud.Catalog

namespace Talmud.CupResidues
open Catalog
set_option autoImplicit false

def cups (p : Person) (u a c : Nat) := u≤a ∧ (p=«rabi» ∧ c=u ∨ p=«rabbi-elazar-b-shimon» ∧ c=a)

theorem agree (u a b c : Nat) (x : cups «rabi» u a b) (y : cups «rabbi-elazar-b-shimon» u a c) : (b=c ↔ u=a) ∧ c-b=a-u := by
  have distinct : «rabi» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold cups at *
  grind

theorem singleCup (b c : Nat) (x : cups «rabi» 1 4 b) (y : cups «rabbi-elazar-b-shimon» 1 4 c) : c=4*b ∧ c-b=3 := by
  have distinct : «rabi» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold cups at *
  grind

end Talmud.CupResidues
