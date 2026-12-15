import VerifiedTalmud.Catalog
/-! 18a:3–4. The first flag marks Rabbi Yehuda’s view, the second the severe form of impurity. The Gemara first infers that the first tanna lets the waters impart even severe impurity. Read as Rabbi Yehuda’s throughout, the flesh imparts the lesser impurity, but not the severe one, since the waters are nullified in its innards. -/
namespace Talmud.YehudaNullifiedInItsInnards
open Catalog

def paragraph3 : List String := ["מאי", "בטלו", "במעיה", "נמי", "בטלו", "מטומאה", "חמורה", "אבל", "טומאה", "קלה", "מטמאו", "מכלל", "דתנא", "קמא", "סבר", "טומאה", "חמורה", "נמי", "מטמאו", "הא", "בשרה", "טמא", "קתני"]
def paragraph4 : List String := ["כולה", "ר'", "יהודה", "היא", "וחסורי", "מיחסרא", "והכי", "קתני", "פרה", "ששתתה", "מי", "חטאת", "בשרה", "טמא", "בד\"א", "טומא'", "קלה", "אבל", "טומאה", "חמורה", "לא", "שרבי", "יהודה", "אומר", "בטלו", "במעיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev imparts (yehudaView severe : Bool) : Bool := !(yehudaView && severe)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 44).take 3 = ["שרבי", "יהודה", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["מכלל", "דתנא", "קמא", "סבר", "טומאה", "חמורה", "נמי", "מטמאו"]) ∧
    (imparts false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 9 = ["אבל", "טומאה", "חמורה", "לא", "שרבי", "יהודה", "אומר", "בטלו", "במעיה"]) ∧
    (imparts true false = true ∧ imparts true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaNullifiedInItsInnards
