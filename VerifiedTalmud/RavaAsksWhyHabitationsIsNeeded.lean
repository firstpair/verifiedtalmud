import VerifiedTalmud.Catalog
/-! 6b:7–8. Model personal obligations as applying everywhere. Use a land-limited obligation as the contrasting case. The geographical contrast motivates the question about the extra word. Its further interpretation lies beyond this paragraph. -/
namespace Talmud.RavaAsksWhyHabitationsIsNeeded
open Catalog

def paragraph7 : List String := ["ואמר", "רבא", "תנא", "מושבות", "קא", "קשיא", "ליה", "מושבות", "מה", "ת\"ל"]
def paragraph8 : List String := ["מכדי", "שבת", "חובת", "הגוף", "היא", "וחובת", "הגוף", "נוהגת", "בין", "בארץ", "בין", "בח\"ל", "מושבות", "דכתב", "רחמנא", "בשבת", "למה", "לי"]

def words : List String := paragraph7 ++ paragraph8
abbrev speaker := «rava»
abbrev applies (personal inLand : Bool) := personal || inLand

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["ואמר", "רבא", "תנא", "מושבות", "קא", "קשיא", "ליה"] ∧
     (words.drop 11).take 4 = ["שבת", "חובת", "הגוף", "היא"]) ∧
    (speaker = «rava» ∧ applies true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["וחובת", "הגוף", "נוהגת", "בין", "בארץ", "בין", "בח\"ל"] ∧
     (words.drop 22).take 6 = ["מושבות", "דכתב", "רחמנא", "בשבת", "למה", "לי"]) ∧
    (applies true l ≠ applies false l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RavaAsksWhyHabitationsIsNeeded
