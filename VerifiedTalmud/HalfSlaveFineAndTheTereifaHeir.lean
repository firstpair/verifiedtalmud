import VerifiedTalmud.Catalog
/-! 43a:10–11. The full fine for a slave is thirty sela; the master of the slave half receives half of it, and half the ransom goes to the heirs. First flag: the ox made him a tereifa; second: he actually died. Rav Adda bar Ahava (unnamed: the catalog has two identical entries) explains that he was made a tereifa and still lives, so “his heirs” is himself. -/
namespace Talmud.HalfSlaveFineAndTheTereifaHeir
open Catalog

def paragraph10 : List String := ["ת\"ש", "המית", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "נותן", "חצי", "קנס", "לרבו", "וחצי", "כופר", "ליורשיו", "ואי", "אמרת", "קידושיו", "לאו", "קידושין", "יורשין", "מנא", "ליה"]
def paragraph11 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "כשעשאו", "טרפה", "ומאי", "יורשיו", "נפשיה"]

def words : List String := paragraph10 ++ paragraph11
abbrev fineShare (fine : Nat) : Nat := fine / 2
abbrev heirIsSelf (tereifa dead : Bool) : Bool := tereifa && !dead

theorem textualCase (k : Nat) :
    ((words.drop 8).take 4 = ["נותן", "חצי", "קנס", "לרבו"]) ∧
    (fineShare 30 = 15 ∧ fineShare (2 * k) = k) := by
  refine ⟨by decide, ?_⟩
  unfold fineShare
  omega

theorem consequence (t : Bool) :
    ((words.drop 28).take 5 = ["כשעשאו", "טרפה", "ומאי", "יורשיו", "נפשיה"]) ∧
    (heirIsSelf true false = true ∧ heirIsSelf t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HalfSlaveFineAndTheTereifaHeir
