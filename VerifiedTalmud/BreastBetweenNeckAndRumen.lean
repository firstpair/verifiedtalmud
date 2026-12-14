import VerifiedTalmud.Catalog
/-! 45a:13. The numbers count ribs on each side and the sides. Two ribs are cut from each of the two sides, four in all. The flags mark tissue reaching down to the neck and up to the rumen. The breast is the part facing the ground between those limits. -/
namespace Talmud.BreastBetweenNeckAndRumen
open Catalog

def words : List String := ["תנו", "רבנן", "איזהו", "חזה", "זה", "הרואה", "את", "הקרקע", "למטה", "עד", "הצואר", "למעלה", "עד", "הכרס", "חותך", "שתי", "צלעות", "משתי", "דפנות", "אילך", "ואילך", "וזהו", "חזה", "הניתן", "לכהנים:"]

abbrev ribsCut (perSide sides : Nat) : Nat := perSide * sides
abbrev inBreast (belowNeck aboveRumen : Bool) : Bool := belowNeck && aboveRumen

theorem textualCase (n : Nat) :
    ((words.drop 14).take 5 = ["חותך", "שתי", "צלעות", "משתי", "דפנות"]) ∧
    (ribsCut 2 2 = 4 ∧ ribsCut n 2 = 2 * n) := by
  refine ⟨by decide, ?_⟩
  unfold ribsCut
  omega

theorem consequence (x : Bool) :
    ((words.drop 8).take 6 = ["למטה", "עד", "הצואר", "למעלה", "עד", "הכרס"]) ∧
    (inBreast true x = x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BreastBetweenNeckAndRumen
