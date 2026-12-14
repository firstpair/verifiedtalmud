import VerifiedTalmud.Catalog
/-! 2b:8–10. The first flag marks a damaged animal, the second that it can be cured; he permits the sale only when it cannot be cured, and Rav Ashi infers that a fetus, which will be fit to work, is like one that can be cured. Rabbi Yehuda of the baraita is taken as Rabbi Yehuda bar Il’ai. The first flag marks a damaged animal, the second that onlookers could confuse the sale with a forbidden one; he permits it only without that confusion. -/
namespace Talmud.FetusSoldToAGentile
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אשי", "ת\"ש", "ר'", "יהודה", "מתיר", "בשבורה", "מפני", "שאינה", "יכולה", "להתרפאות", "הא", "יכולה", "להתרפאות", "אסור", "והאי", "נמי", "כיכול", "להתרפאות", "דמי", "שמע", "מינה"]
def paragraph9 : List String := ["איבעיא", "להו", "מכר", "בהמה", "לעובריה", "מאי", "תיבעי", "לר'", "יהודה", "תיבעי", "לרבנן"]
def paragraph10 : List String := ["תיבעי", "לרבי", "יהודה", "עד", "כאן", "לא", "קא", "שרי", "ר'", "יהודה", "אלא", "בשבורה", "דלא", "אתיא", "לאיחלופי", "אבל", "שלמה", "דאתיא", "לאיחלופי", "אסר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev saleAllowed (damaged curable : Bool) := damaged && !curable
abbrev permittedByYehuda (damaged confusable : Bool) := damaged && !confusable

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["ר'", "יהודה", "מתיר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["מפני", "שאינה", "יכולה", "להתרפאות"]) ∧
    (saleAllowed true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 5 = ["אלא", "בשבורה", "דלא", "אתיא", "לאיחלופי"]) ∧
    (permittedByYehuda true x = !x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FetusSoldToAGentile
