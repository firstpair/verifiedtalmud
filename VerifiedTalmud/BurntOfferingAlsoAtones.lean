import VerifiedTalmud.Catalog
/-! 26b:1–2. The flags mark an offering mainly for atonement and one that atones in some measure. A burnt offering atones for a neglected positive mitzva, so on this side the owner does not delay it. The flags mark wool plucked by hand and wool that fell out by itself. Plucked wool is forbidden; wool that came out by itself is permitted. -/
namespace Talmud.BurntOfferingAlsoAtones
open Catalog

def paragraph1 : List String := ["דעיקר", "לאו", "לכפרה", "אתי", "משהי", "לה", "או", "דלמא", "כיון", "דעולה", "נמי", "מכפרא", "אעשה", "לא", "משהי", "לה"]
def paragraph2 : List String := ["ת\"ש", "התולש", "צמר", "מבכור", "תם", "אע\"פ", "שנולד", "בו", "מום", "שחטו", "אסור", "טעמא", "דתולש", "הא", "נתלש", "שרי", "וכל", "שכן", "עולה", "דלא", "משהי", "לה"]

def words : List String := paragraph1 ++ paragraph2
abbrev delays (mainlyAtonement atonesSomewhat : Bool) : Bool := !mainlyAtonement && !atonesSomewhat
abbrev woolPermitted (plucked fellOut : Bool) : Bool := !plucked && fellOut

theorem textualCase  :
    ((words.drop 8).take 8 = ["כיון", "דעולה", "נמי", "מכפרא", "אעשה", "לא", "משהי", "לה"]) ∧
    (delays false false = true ∧ delays false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 5 = ["טעמא", "דתולש", "הא", "נתלש", "שרי"]) ∧
    (woolPermitted false true = true ∧ woolPermitted true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurntOfferingAlsoAtones
