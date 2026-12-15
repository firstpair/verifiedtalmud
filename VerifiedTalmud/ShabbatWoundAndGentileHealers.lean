import VerifiedTalmud.Catalog
/-! 27b:12. The first flag marks treatment by a gentile, the second a wound for which Shabbat is desecrated. For such a wound one is not treated by gentiles. The flags are as above. The rule concerns gentile healers; treatment by others is not restricted by it. The paragraph then begins a second version of the statement. -/
namespace Talmud.ShabbatWoundAndGentileHealers
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "כל", "מכה", "שמחללין", "עליה", "את", "השבת", "אין", "מתרפאין", "מהן", "ואיכא", "דאמרי", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר\"י", "כל"]

abbrev mayBeTreated (byGentile overridesShabbat : Bool) : Bool := !(byGentile && overridesShabbat)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 9 = ["כל", "מכה", "שמחללין", "עליה", "את", "השבת", "אין", "מתרפאין", "מהן"]) ∧
    (mayBeTreated true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 7 = ["ואיכא", "דאמרי", "אמר", "רבה", "בר", "בר", "חנה"]) ∧
    (mayBeTreated false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShabbatWoundAndGentileHealers
