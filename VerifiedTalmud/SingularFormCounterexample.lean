import VerifiedTalmud.Catalog

namespace Talmud.SingularFormCounterexample
open Catalog
set_option autoImplicit false

def hypothesis (p : Person) (s : Prop) (n : Nat) := p=«rav-aha-b-rav-iqa» ∧ (s → n=1)

theorem test (s : Prop) (x : hypothesis «rav-aha-b-rav-iqa» s 2) : ¬s ∧ hypothesis «rav-aha-b-rav-iqa» s 1 := by
  unfold hypothesis at *
  grind

theorem replace (n : Nat) (x : n=2) : ¬(hypothesis «rav-aha-b-rav-iqa» True n) ∧ hypothesis «rav-aha-b-rav-iqa» True 1 := by
  unfold hypothesis at *
  grind

end Talmud.SingularFormCounterexample
