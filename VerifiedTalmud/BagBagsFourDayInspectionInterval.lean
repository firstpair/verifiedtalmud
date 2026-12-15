import VerifiedTalmud.Catalog
/-! 49b:8–9. Measure elapsed days for the Paschal example. Translate both endpoints by the same number of days. This preserves the interval transferred by the verbal analogy. -/
namespace Talmud.BagBagsFourDayInspectionInterval
open Catalog

def paragraph8 : List String := ["דתניא", "בן", "בג", "בג", "אומר", "מנין", "לתמיד", "שטעון", "ביקור", "ד'", "ימים", "קודם", "שחיטה", "תלמוד", "לומר", "(במדבר", "כח,", "ב)", "תשמרו", "להקריב", "לי", "במועדו", "ולהלן", "הוא", "אומר", "(שמות", "יב,", "ו)", "והיה", "לכם", "למשמרת", "עד", "ארבעה", "עשר", "יום"]
def paragraph9 : List String := ["מה", "להלן", "טעון", "ביקור", "ארבעה", "ימים", "קודם", "שחיטה", "אף", "כאן", "טעון", "ביקור", "ארבעה", "ימים", "קודם", "שחיטה"]

def words : List String := paragraph8 ++ paragraph9
abbrev inspected (start slaughter : Nat) := start + 4 = slaughter

def inPassage (p : Person) : Bool :=
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 1).take 3 = ["בן", "בג", "בג"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 0).take 5 = ["דתניא", "בן", "בג", "בג", "אומר"] ∧
     (words.drop 28).take 7 = ["והיה", "לכם", "למשמרת", "עד", "ארבעה", "עשר", "יום"]) ∧
    (inspected d 14 ↔ d = 10) := by
  refine ⟨by decide, ?_⟩
  unfold inspected
  omega

theorem consequence (s t k : Nat) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 35).take 16 = ["מה", "להלן", "טעון", "ביקור", "ארבעה", "ימים", "קודם", "שחיטה", "אף", "כאן", "טעון", "ביקור", "ארבעה", "ימים", "קודם", "שחיטה"]) ∧
    (inspected (s + k) (t + k) ↔ inspected s t) := by
  refine ⟨by decide, ?_⟩
  unfold inspected
  omega

end Talmud.BagBagsFourDayInspectionInterval
