import VerifiedTalmud.Catalog
/-! 34b:5–6. Count explicit question markers in this paragraph alone and check its final word. For a keeper offering payment, require the additional oath denying possession because the keeper may covet the item. -/
namespace Talmud.UnresolvedPaymentsAndHunasOath
open Catalog

def paragraph5 : List String := ["שילם", "מחצה", "מאי", "שאל", "שתי", "פרות", "ושילם", "אחת", "מהן", "מאי", "שאל", "מן", "השותפין", "ושילם", "לאחד", "מהן", "מאי", "שותפין", "ששאלו", "ושילם", "אחד", "מהן", "מאי", "שאל", "מן", "האשה", "ושילם", "לבעלה", "מאי", "אשה", "ששאלה", "ושילם", "בעלה", "מאי", "תיקו"]
def paragraph6 : List String := ["אמר", "רב", "הונא", "משביעין", "אותו", "שבועה", "שאינה", "ברשותו", "מאי", "טעמא", "חיישינן", "שמא", "עיניו", "נתן", "בה"]

def words : List String := paragraph5 ++ paragraph6
abbrev paymentQuestions := paragraph5.filter (· == "מאי")
abbrev clearsConcern (offersPayment swearsAbsent : Bool) := offersPayment && swearsAbsent

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 36).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["שילם", "מחצה", "מאי"] ∧
     (words.drop 29).take 6 = ["אשה", "ששאלה", "ושילם", "בעלה", "מאי", "תיקו"]) ∧
    (paymentQuestions.length = 6 ∧ paragraph5.getLast? = some "תיקו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 35).take 8 = ["אמר", "רב", "הונא", "משביעין", "אותו", "שבועה", "שאינה", "ברשותו"] ∧
     (words.drop 45).take 5 = ["חיישינן", "שמא", "עיניו", "נתן", "בה"]) ∧
    (clearsConcern true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.UnresolvedPaymentsAndHunasOath
