import VerifiedTalmud.Catalog
/-! 76a:3–4. One may not cook Sabbatical-year vegetables in teruma oil, lest sanctified food be brought to unfitness, and Rabbi Shimon permits it; the flags mark limiting the eating and rabbinic teruma. Rabbi Shimon of the mishna is Rabbi Shimon bar Yoḥai. As with the spices: teruma of vegetables is rabbinic, so the concern does not apply. -/
namespace Talmud.SabbaticalVegetablesInTerumaOil
open Catalog

def paragraph3 : List String := ["כי", "אתא", "לקמיה", "דרב", "יוסף", "אמר", "ליה", "אמאי", "לא", "תותביה", "מהא", "אין", "מבשלין", "ירק", "של", "שביעית", "בשמן", "של", "תרומה", "שלא", "יביאו", "קדשים", "לבית", "הפסול", "ור'", "שמעון", "מתיר"]
def paragraph4 : List String := ["א\"ל", "אביי", "ולאו", "מי", "אותביתיה", "מהא", "דתבלין", "ואמר", "לי", "הנח", "לתרומת", "תבלין", "דרבנן", "הכא", "נמי", "(תרומה)", "תרומת", "ירק", "דרבנן", "אי", "הכי", "איפכא", "מיבעיא", "ליה", "למיתני", "ירק", "של", "תרומה", "בשמן", "של", "שביעית"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbiddenToCook (sage : Person) (limitsEating rabbinic : Bool) : Bool := limitsEating && !rabbinic && !decide (sage = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["דרב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 27).take 2 = ["א\"ל", "אביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 3 = ["ור'", "שמעון", "מתיר"]) else
  false

theorem textualCase (l r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 5 = ["שלא", "יביאו", "קדשים", "לבית", "הפסול"]) ∧
    (forbiddenToCook «shimon-bar-yochai» l r = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem consequence (p : Person) (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 3 = ["תרומת", "ירק", "דרבנן"]) ∧
    (forbiddenToCook p l true = false) := by
  refine ⟨by decide, ?_⟩
  simp [forbiddenToCook]

end Talmud.SabbaticalVegetablesInTerumaOil
