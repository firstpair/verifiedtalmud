import VerifiedTalmud.Catalog
/-! 55a:1–2. The middle band runs from a log up to a se’a; a se’a is twenty-four log. The Gemara asks whether a vessel of exactly one log or exactly one se’a is treated as below or above, and answers that it may be treated as above. The model keeps the endpoints out of the middle band and claims only vessels strictly between them. -/
namespace Talmud.VesselUpToALogOrASea
open Catalog

def paragraph1 : List String := ["שיעורן", "בכדי", "סיכת", "קטן", "ועד", "לוג", "מאי", "לאו", "לוג", "כלמטה", "לא", "לוג", "כלמעלה"]
def paragraph2 : List String := ["ת\"ש", "מלוג", "עד", "סאה", "ברביעית", "מאי", "לאו", "סאה", "כלמטה", "לא", "סאה", "כלמעלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev logsInSea (sea : Nat) : Nat := 24 * sea
abbrev middleBand (logs : Nat) : Bool := decide (1 < logs ∧ logs < 24)

theorem textualCase (s : Nat) :
    ((words.drop 14).take 4 = ["מלוג", "עד", "סאה", "ברביעית"]) ∧
    (s = 1 → logsInSea s = 24) := by
  refine ⟨by decide, ?_⟩
  unfold logsInSea
  omega

theorem consequence  :
    ((words.drop 0).take 6 = ["שיעורן", "בכדי", "סיכת", "קטן", "ועד", "לוג"]) ∧
    (middleBand 2 = true ∧ middleBand 1 = false ∧ middleBand 24 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselUpToALogOrASea
