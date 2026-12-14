import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4a:10. Rabbi Yehoshua invokes mixing the cup and Ben Azzai drinking it.
MODEL: Take operation durations in the same units with no assumed ordering. Test reaching each threshold for the same elapsed time.
-/
namespace Talmud.CupPreparationStandards
open Catalog

def test (v : Person) (m d t : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ m≤t ∨ v=«shimon-b-azzai» ∧ d≤t

theorem criterion (m d t : Nat) :
    test «rabbi-yehoshua-b-hananyah» m d t ∧ ¬test «shimon-b-azzai» m d t ↔ m≤t ∧ t<d := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«shimon-b-azzai»] at * <;> grind

theorem boundary (m d t : Nat) :
    test «rabbi-yehoshua-b-hananyah» m d t ∧ test «shimon-b-azzai» m d t ↔ max m d≤t := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«shimon-b-azzai»] at * <;> grind

end Talmud.CupPreparationStandards
