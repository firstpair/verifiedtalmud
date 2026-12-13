import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 104b:7. Rabbi Yoḥanan links affliction of Israel with elevation to leadership.
MODEL: Treat the homily as a necessary implication. Partition rivals as elevated or not, retaining unknown causes for elevation.
-/
namespace Talmud.AdversaryAndRank
open Catalog

def test (v : Person) (rivals elevated overlap : Nat) := v=«rabbi-yochanan-b-napacha» ∧ overlap=rivals ∧ overlap≤elevated

theorem criterion (r e o : Nat) (h : test «rabbi-yochanan-b-napacha» r e o) :
    o=e ↔ e≤r := by
  simp [test] at * <;> grind

theorem boundary (r e o a b : Nat) (h : test «rabbi-yochanan-b-napacha» r e o) :
    test «rabbi-yochanan-b-napacha» (r+a) (e+b) (o+a) ↔ a≤e-r+b := by
  simp [test] at * <;> grind

end Talmud.AdversaryAndRank
