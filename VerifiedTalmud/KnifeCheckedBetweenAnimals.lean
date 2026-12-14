import VerifiedTalmud.Catalog
/-! 10b:4–5. The model follows Rav Ḥisda, who attributes the nick to a neck bone. The first animal is fit either way. It validates the later animals. Rav Kahana is not linked to a catalog entry because several sages bear the name. -/
namespace Talmud.KnifeCheckedBetweenAnimals
open Catalog

def paragraph4 : List String := ["ואיבעית", "אימא", "לעולם", "כרב", "הונא", "דאי", "כרב", "חסדא", "מכדי", "מתלא", "תלינן", "ממאי", "דבעצם", "דמפרקת", "דקמייתא", "איפגים", "דלמא", "בעצם", "דמפרקת", "דבתרייתא", "איפגים"]
def paragraph5 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "רב", "כהנא", "מצריך", "בדיקותא", "בין", "כל", "חדא", "וחדא", "כמאן", "כרב", "הונא", "ולמיפסל", "קמייתא", "לא", "כרב", "חסדא", "ולאכשורי", "בתרייתא"]

def words : List String := paragraph4 ++ paragraph5
abbrev fit (isFirst checkedBetween : Bool) := isFirst || checkedBetween

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 3 = ["לעולם", "כרב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 3 = ["דאי", "כרב", "חסדא"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 23).take 6 = ["רב", "אחא", "בריה", "דרבא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 4 = ["לרב", "אשי", "רב", "כהנא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 5 = ["דלמא", "בעצם", "דמפרקת", "דבתרייתא", "איפגים"]) ∧
    (fit true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 40).take 7 = ["ולמיפסל", "קמייתא", "לא", "כרב", "חסדא", "ולאכשורי", "בתרייתא"]) ∧
    (fit false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KnifeCheckedBetweenAnimals
