import VerifiedTalmud.Catalog
/-! 40a:1. The flags mark that the host transferred ownership of the portions and that he did so on the festival eve. Without that, the portions keep the host’s boundary. If he transferred the portions to them on the eve of the festival they may carry them; a transfer on the festival itself does not help. -/
namespace Talmud.GuestsMayNotCarryTheirPortions
open Catalog

def words : List String := ["מי", "שזמן", "אצלו", "אורחים", "לא", "יוליכו", "בידם", "מנות", "אלא", "אם", "כן", "זכה", "להם", "מנותיהם", "מערב", "יו\"ט:"]

abbrev mayTake (transferred onEve : Bool) : Bool := transferred && onEve

theorem textualCase (e : Bool) :
    ((words.drop 4).take 4 = ["לא", "יוליכו", "בידם", "מנות"]) ∧
    (mayTake false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    ((words.drop 8).take 7 = ["אלא", "אם", "כן", "זכה", "להם", "מנותיהם", "מערב"]) ∧
    (mayTake true true = true ∧ mayTake t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GuestsMayNotCarryTheirPortions
