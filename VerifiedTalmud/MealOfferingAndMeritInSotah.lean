import VerifiedTalmud.Catalog
/-! 20b:8–9. Rabbi Shimon (ר"ש, taken as Rabbi Shimon bar Yoḥai) puts the meal-offering first but denies that merit delays the bitter water; the mishna needs both. Rabbi Akiva puts the meal-offering first, like Rabbi Shimon, and holds that merit delays, like the Rabbis. The flags are those two positions. -/
namespace Talmud.MealOfferingAndMeritInSotah
open Catalog

def paragraph8 : List String := ["אימא", "סיפא", "יש", "לה", "זכות", "היתה", "תולה", "לה", "אתאן", "לרבנן", "דאי", "ר\"ש", "האמר", "אין", "זכות", "תולה", "במים", "המרים"]
def paragraph9 : List String := ["אמר", "רב", "חסדא", "הא", "מני", "ר\"ע", "היא", "דאמר", "מקריב", "את", "מנחתה", "ואח\"כ", "משקה", "ובזכות", "סבר", "לה", "כרבנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev matchesMishna (mealFirst meritDelays : Bool) := mealFirst && meritDelays

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["ר\"ש", "האמר"]) else
  if p = «rav-chisda» then decide ((words.drop 18).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 23).take 2 = ["ר\"ע", "היא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 5 = ["אין", "זכות", "תולה", "במים", "המרים"]) ∧
    (matchesMishna true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 4 = ["ובזכות", "סבר", "לה", "כרבנן"]) ∧
    (matchesMishna m d = true ↔ (m = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.MealOfferingAndMeritInSotah
