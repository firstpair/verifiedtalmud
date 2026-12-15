import VerifiedTalmud.Catalog
/-! 87b:16. Without a shared eruv neither set of residents can draw through the upper balcony. The pair records the upper and lower groups in order. No. Both permissions change together when they establish a joint eruv. The upper partition is assumed throughout. -/
namespace Talmud.OneUpperPartitionAndTwoBalconies
open Catalog

def words : List String := ["וכן", "שתי", "גזוזטראות", "זו", "למעלה", "מזו", "עשו", "לעליונה", "ולא", "עשו", "לתחתונה", "שתיהן", "אסורות", "עד", "שיערבו:"]

abbrev drawing (jointEruv : Bool) : Bool × Bool := (jointEruv,jointEruv)

theorem textualCase  :
    ((words.drop 6).take 7 = ["עשו", "לעליונה", "ולא", "עשו", "לתחתונה", "שתיהן", "אסורות"]) ∧
    (drawing false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 11).take 4 = ["שתיהן", "אסורות", "עד", "שיערבו:"]) ∧
    ((drawing e).1 = (drawing e).2 ∧ (drawing e).1 = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OneUpperPartitionAndTwoBalconies
