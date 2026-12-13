import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 19:1:3. For items resting in the alley Rabbi Yoḥanan allows the entire alley while Rav limits movement to four cubits.
MODEL: Measure whole cubits within a beam-marked alley without joint participation. Hold the starting point at one end and exclude movement between domains.
-/
namespace Talmud.AlleyVesselTravel
open Catalog

def test (v : Person) (length travel : Nat) := travel≤length ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rav» ∧ travel≤4)

theorem criterion (l t : Nat) :
    test «rabbi-yochanan-b-napacha» l t ∧ ¬test «rav» l t ↔ 4<t ∧ t≤l := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (l : Nat) :
    (∀ t, test «rabbi-yochanan-b-napacha» l t ↔ test «rav» l t) ↔ l≤4 := by
  constructor
  · intro h
    simpa [test,«rabbi-yochanan-b-napacha»,«rav»] using h l
  · intro h t
    simp [test,«rabbi-yochanan-b-napacha»,«rav»] <;> omega

end Talmud.AlleyVesselTravel
