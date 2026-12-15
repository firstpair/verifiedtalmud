import VerifiedTalmud.Catalog
/-! 95b:8. The flags mark cooking and absorption. The oven was metal. Same flags. Meal offering remnants were baked in it, with cooking and absorption; without absorption earthenware would have done. -/
namespace Talmud.TempleOvenWasMetal
open Catalog

def words : List String := ["ת\"ש", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "תנור", "של", "מקדש", "של", "מתכת", "היה", "ואי", "ס\"ד", "בישול", "בלא", "בלוע", "לא", "קפיד", "ניעביד", "של", "חרס", "כיון", "דאיכא", "שירי", "מנחות", "דאפייתן", "בתנור", "ואיכא", "בישול", "ובילוע", "עבדינן", "של", "מתכת"]

abbrev mustBeMetal (cooked absorbed : Bool) : Bool := cooked && absorbed

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 5).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 8).take 6 = ["תנור", "של", "מקדש", "של", "מתכת", "היה"]) ∧
    (mustBeMetal true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 33).take 3 = ["עבדינן", "של", "מתכת"]) ∧
    (mustBeMetal c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TempleOvenWasMetal
