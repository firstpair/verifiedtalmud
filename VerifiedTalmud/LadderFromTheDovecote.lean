import VerifiedTalmud.Catalog
/-! 22b:9–10. The number is the distance in cubits. Four cubits keep a mongoose from jumping from the ladder to the dovecote. The flags mark a slanted gutter and that one can walk beneath it. With a slanted gutter one walks under it anyway, so trampling is no concern. -/
namespace Talmud.LadderFromTheDovecote
open Catalog

def paragraph9 : List String := ["תא", "שמע", "ואת", "הכותל", "מן", "המזחילה", "ד'", "אמות", "כדי", "שיהא", "זוקף", "את", "הסולם", "טעמא", "משום", "סולם", "אבל", "משום", "דוושא", "לא", "הכא", "במאי", "עסקינן", "במזחילה", "משופעת", "דאי", "משום", "דוושא", "הוא", "הא", "קא", "אזיל", "ואתי", "תותיה:"]
def paragraph10 : List String := ["מתני׳", "מרחיקין", "את", "הסולם", "מן", "השובך", "ארבע", "אמות", "כדי", "שלא", "תקפוץ", "הנמייה", "ואת", "הכותל", "מן", "המזחילה", "ד'", "אמות", "כדי", "שיהא", "זוקף", "את", "הסולם:"]

def words : List String := paragraph9 ++ paragraph10
abbrev farEnough (cubits : Nat) : Prop := 4 ≤ cubits
abbrev tramplingMatters (slanted canWalkUnder : Bool) : Bool := !(slanted && canWalkUnder)

theorem textualCase (c : Nat) :
    ((words.drop 35).take 7 = ["מרחיקין", "את", "הסולם", "מן", "השובך", "ארבע", "אמות"]) ∧
    (farEnough 4 ∧ (farEnough c → 4 ≤ c)) := by
  refine ⟨by decide, ?_⟩
  unfold farEnough
  omega

theorem consequence (w : Bool) :
    ((words.drop 20).take 5 = ["הכא", "במאי", "עסקינן", "במזחילה", "משופעת"]) ∧
    (tramplingMatters true true = false ∧ tramplingMatters false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LadderFromTheDovecote
