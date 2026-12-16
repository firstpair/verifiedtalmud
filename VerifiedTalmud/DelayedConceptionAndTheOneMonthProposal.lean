import VerifiedTalmud.Catalog
/-! 42a:13–15. Use the passage’s hypothetical counts of nine months from the first starting point and seven from the second. With immediate conception after remarriage the two endpoints coincide for a two month wait. Allow the second starting point to be delayed after remarriage. One further month restores the coincidence that the proposal sought to avoid. -/
namespace Talmud.DelayedConceptionAndTheOneMonthProposal
open Catalog

def paragraph13 : List String := ["בשלמא", "תמתין", "ב'", "חדשים", "ותנשא", "לא", "דהיינו", "ספיקא", "אי", "בר", "תשעה", "לקמא", "אי", "בר", "שבעה", "לבתרא"]
def paragraph14 : List String := ["אלא", "תמתין", "חדש", "אחד", "ותנשא", "ואי", "לשבעה", "ילדה", "האי", "בר", "שבעה", "לבתרא", "הוא", "ואי", "לתמניא", "ילדה", "האי", "בר", "תשעה", "לקמא", "הוא"]
def paragraph15 : List String := ["אי", "נמי", "לתמניא", "ילדה", "איכא", "למימר", "דבתרא", "הוא", "דלמא", "אישתהויי", "אישתהא", "חדש", "אחד", "ואיעבר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev sameMonth110 (wait delay : Nat) := wait + delay + 7 = 9

theorem textualCase (w : Nat) :
    ((words.drop 1).take 3 = ["תמתין", "ב'", "חדשים"] ∧
     (words.drop 8).take 8 = ["אי", "בר", "תשעה", "לקמא", "אי", "בר", "שבעה", "לבתרא"]) ∧
    (sameMonth110 w 0 ↔ w = 2) := by
  refine ⟨by decide, ?_⟩
  unfold sameMonth110
  omega

theorem consequence (d : Nat) :
    ((words.drop 17).take 3 = ["תמתין", "חדש", "אחד"] ∧
     (words.drop 29).take 3 = ["ואי", "לתמניא", "ילדה"] ∧
     (words.drop 45).take 6 = ["דלמא", "אישתהויי", "אישתהא", "חדש", "אחד", "ואיעבר"]) ∧
    (sameMonth110 1 d ↔ d = 1) := by
  refine ⟨by decide, ?_⟩
  unfold sameMonth110
  omega

end Talmud.DelayedConceptionAndTheOneMonthProposal
