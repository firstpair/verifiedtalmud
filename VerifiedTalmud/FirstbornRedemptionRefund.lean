import VerifiedTalmud.Catalog
/-! 48b:13–15. Each father gives five sela for his firstborn son. He received ten sela and returns five. -/
namespace Talmud.FirstbornRedemptionRefund
open Catalog

def paragraph13 : List String := ["אחת", "בכרה", "ואחת", "שלא", "בכרה", "וילדו", "שני", "זכרים", "נותן", "חמש", "סלעים", "לכהן", "מת", "אחד", "מהן", "בתוך", "שלשים", "יום", "האב", "פטור"]
def paragraph14 : List String := ["מת", "האב", "והבנים", "קיימים", "ר\"מ", "אומר", "אם", "נתנו", "עד", "שלא", "חלקו", "נתנו", "ואם", "לאו", "פטורין", "ר'", "יהודה", "אומר", "נתחייבו", "נכסים", "זכר", "ונקבה", "אין", "לכהן", "כלום"]
def paragraph15 : List String := ["שתי", "נשים", "של", "שני", "אנשים", "שלא", "בכרו", "וילדו", "ב'", "זכרים", "זה", "נותן", "חמש", "סלעים", "לכהן", "וזה", "נותן", "חמש", "סלעים", "מת", "אחד", "מהם", "בתוך", "שלשים", "אם", "לכהן", "אחד", "נתנו", "יחזיר", "להם", "חמש", "סלעים", "אם", "לשני", "כהנים", "נתנו", "אינן", "יכולין", "להוציא", "מידם"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 9 = ["זה", "נותן", "חמש", "סלעים", "לכהן", "וזה", "נותן", "חמש", "סלעים"]) ∧
    (a = 5 → b = 5 → a + b = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (got back : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 69).take 8 = ["אם", "לכהן", "אחד", "נתנו", "יחזיר", "להם", "חמש", "סלעים"]) ∧
    (got = 10 → back = 5 → got - back = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstbornRedemptionRefund
