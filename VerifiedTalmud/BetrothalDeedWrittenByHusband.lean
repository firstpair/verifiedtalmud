import VerifiedTalmud.Catalog
/-! 9a:7–8. The flags mark a sale and a deed written by the one who gives. In a sale the seller writes; in betrothal the husband, who receives, writes. The objector, Rabbi Zeira bar Memel, has no catalog entry and is not named. Each verse ties the deed to a different party: the sale to the seller, betrothal to the husband. So a deed written by the giving father would not do. -/
namespace Talmud.BetrothalDeedWrittenByHusband
open Catalog

def paragraph7 : List String := ["מתקיף", "לה", "ר'", "זירא", "בר", "ממל", "הא", "לא", "דמי", "האי", "שטרא", "לשטר", "זביני", "התם", "מוכר", "כותב", "לו", "שדי", "מכורה", "לך", "הכא", "בעל", "כותב", "בתך", "מקודשת", "לי"]
def paragraph8 : List String := ["אמר", "רבא", "התם", "מעניינא", "דקרא", "והכא", "מעניינא", "דקרא", "התם", "כתיב", "(ויקרא", "כה,", "כה)", "ומכר", "מאחוזתו", "במוכר", "תלה", "רחמנא", "הכא", "כתיב", "(דברים", "כב,", "יג)", "כי", "יקח", "בבעל", "תלה", "רחמנא"]

def words : List String := paragraph7 ++ paragraph8
abbrev rightWriter (isSale writerIsGiver : Bool) := isSale == writerIsGiver

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 26).take 3 = ["אמר", "רבא", "התם"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 13 = ["התם", "מוכר", "כותב", "לו", "שדי", "מכורה", "לך", "הכא", "בעל", "כותב", "בתך", "מקודשת", "לי"]) ∧
    (rightWriter s w = true ↔ s = w) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 3 = ["במוכר", "תלה", "רחמנא"] ∧
     (words.drop 51).take 3 = ["בבעל", "תלה", "רחמנא"]) ∧
    (rightWriter false true = false ∧ rightWriter true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BetrothalDeedWrittenByHusband
