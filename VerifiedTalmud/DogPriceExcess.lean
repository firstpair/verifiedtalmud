import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 57a:4-5. Rav Ashi explains why a dog worth more than any one of ten lambs cannot be matched to just one.
MODEL: Take equal units for the ten lambs on one side and an excess over one unit on the other. Balance two shares and leave allocation among the other nine unspecified.
-/
namespace Talmud.DogPriceExcess
open Catalog

def test (v : Person) (l x r : Nat) := v=«rav-ashi» ∧ (0<l ∧ l+x+r=10*l)

theorem criterion (l x r : Nat) (h : test «rav-ashi» l x r) :
    l<l+x ↔ r<9*l := by
  simp [test] at * <;> grind

theorem boundary (l x r : Nat) (h : test «rav-ashi» l x r) :
    x=9*l-r ∧ (r=0 ↔ x=9*l) := by
  simp [test] at * <;> grind

end Talmud.DogPriceExcess
