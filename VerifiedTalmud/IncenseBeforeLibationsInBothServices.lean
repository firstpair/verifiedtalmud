import VerifiedTalmud.Catalog
/-! 34a:10–11. The first coordinate means incense precedes the limbs and the second that it precedes libations. Apply Yohanan’s analogy to the latter. Compare the limb relation while retaining the shared precedence over libations. -/
namespace Talmud.IncenseBeforeLibationsInBothServices
open Catalog

def paragraph10 : List String := ["ושל", "בין", "הערבים", "היתה", "קריבה", "בין", "איברים", "לנסכים", "וכו'", "מנא", "הני", "מילי", "אמר", "ר'", "יוחנן", "דאמר", "קרא", "(במדבר", "כח,", "ח)", "כמנחת", "הבקר", "וכנסכו", "תעשה", "מה", "מנחת", "הבקר", "קטורת", "קודמת", "לנסכים", "אף", "כאן", "קטורת", "קודמת", "לנסכים"]
def paragraph11 : List String := ["אי", "מה", "להלן", "קטורת", "קודמת", "לאיברים", "אף", "כאן", "קטורת", "קודמת", "לאיברים", "מי", "כתיב", "כאיברי", "הבקר", "כמנחת", "הבקר", "כתיב", "כמנחת", "הבקר", "ולא", "כאיברי", "הבקר"]

def words : List String := paragraph10 ++ paragraph11
abbrev incenseOrder (morning : Bool) := (morning,true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["אמר", "ר'", "יוחנן"] ∧
     (words.drop 24).take 11 = ["מה", "מנחת", "הבקר", "קטורת", "קודמת", "לנסכים", "אף", "כאן", "קטורת", "קודמת", "לנסכים"]) ∧
    ((incenseOrder m).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 11 = ["אי", "מה", "להלן", "קטורת", "קודמת", "לאיברים", "אף", "כאן", "קטורת", "קודמת", "לאיברים"] ∧
     (words.drop 53).take 5 = ["כמנחת", "הבקר", "ולא", "כאיברי", "הבקר"]) ∧
    ((incenseOrder false).1 ≠ (incenseOrder true).1 ∧ (incenseOrder false).2 = (incenseOrder true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseBeforeLibationsInBothServices
