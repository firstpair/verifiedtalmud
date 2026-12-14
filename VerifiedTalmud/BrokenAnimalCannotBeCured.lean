import VerifiedTalmud.Catalog
/-! 2b:3–5. Because it cannot be cured; the first flag marks the break, the second whether a cure is possible. A fetus will develop in the natural course, like an animal that can be cured, so its sale stays forbidden; the second flag is set. -/
namespace Talmud.BrokenAnimalCannotBeCured
open Catalog

def paragraph3 : List String := ["אמר", "רב", "אשי", "ת\"ש", "רבי", "יהודה", "מתיר", "בשבורה", "מפני", "שאינה", "יכולה", "להתרפאות", "הא", "יכולה", "להתרפאות", "אסר", "והא", "עובר", "נמי", "כיכול", "להתרפאות", "דמי", "שמע", "מינה"]
def paragraph4 : List String := ["ואיכא", "דמתני", "לה", "אמתני'", "והמוכר", "לו", "אע\"פ", "שאינו", "רשאי", "לימא", "מתני'", "דלא", "כרבי", "יהודה", "דתנן", "רבי", "יהודה", "מתיר", "בשבורה"]
def paragraph5 : List String := ["אפילו", "תימא", "רבי", "יהודה", "שבורה", "לאו", "היינו", "אורחיה", "עובר", "היינו", "אורחיה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev maySell (broken curable : Bool) := broken && !curable

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "רב", "אשי", "ת\"ש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["רבי", "יהודה", "מתיר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["מפני", "שאינה", "יכולה", "להתרפאות"]) ∧
    (maySell true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 6 = ["שבורה", "לאו", "היינו", "אורחיה", "עובר", "היינו"]) ∧
    (maySell f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BrokenAnimalCannotBeCured
