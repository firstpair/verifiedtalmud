import VerifiedTalmud.Catalog
/-! 16a:10–11. Whether a suspended partition permits: 1 if it does, 0 if not, with a ten-handbreadth partition. Ten handbreadths, above, below or within its rim; Rabban Shimon ben Gamliel disagrees after this. Which Rabban Shimon ben Gamliel is not decided here; the (1) entry is used. -/
namespace Talmud.SuspendedPartitionInTheCistern
open Catalog

def paragraph10 : List String := ["גמ׳", "במאי", "קמיפלגי", "מר", "סבר", "מחיצה", "תלויה", "מתרת", "ומר", "סבר", "מחיצה", "תלויה", "אינה", "מתרת"]
def paragraph11 : List String := ["תנן", "התם", "בור", "שבין", "שתי", "חצירות", "אין", "ממלאין", "ממנה", "בשבת", "אלא", "אם", "כן", "עשה", "לה", "מחיצה", "עשרה", "טפחים", "בין", "מלמעלה", "בין", "מלמטה", "בין", "בתוך", "אוגנו", "רבן", "שמעון", "בן", "גמליאל", "אומר"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitsWater (suspendedPermits height : Nat) : Bool := decide (suspendedPermits = 1) && decide (10 ≤ height)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel» then decide ((words.drop 39).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 3).take 10 = ["מר", "סבר", "מחיצה", "תלויה", "מתרת", "ומר", "סבר", "מחיצה", "תלויה", "אינה"]) ∧
    (permitsWater 1 10 = true ∧ permitsWater 0 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel» = true ∧
     (words.drop 27).take 9 = ["עשה", "לה", "מחיצה", "עשרה", "טפחים", "בין", "מלמעלה", "בין", "מלמטה"]) ∧
    (permitsWater 1 9 = false ∧ permitsWater 1 10 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuspendedPartitionInTheCistern
