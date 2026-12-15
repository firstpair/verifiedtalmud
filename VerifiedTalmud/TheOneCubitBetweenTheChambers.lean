import VerifiedTalmud.Catalog
/-! 52a:6–7. Sum the listed east-west widths in cubits and solve for the intervening width. Assign the cubit to either side for classification only. The combined physical span remains the same. -/
namespace Talmud.TheOneCubitBetweenTheChambers
open Catalog

def paragraph6 : List String := ["דתנן", "ההיכל", "מאה", "על", "מאה", "ברום", "מאה", "כותל", "אולם", "חמש", "והאולם", "אחת", "עשרה", "כותל", "ההיכל", "שש", "וארכו", "ארבעים", "אמה", "ואמה", "טרקסין", "וכ'", "אמה", "בית", "קדשי", "הקדשים", "כותל", "ההיכל", "שש", "והתא", "שש", "וכותל", "התא", "חמש"]
def paragraph7 : List String := ["אלא", "קדושתיה", "אי", "כלפנים", "אי", "כלחוץ"]

def words : List String := paragraph6 ++ paragraph7
abbrev spanWith (partition : Nat) := 5 + 11 + 6 + 40 + partition + 20 + 6 + 6 + 5
abbrev inner (countsInside : Bool) : Nat := if countsInside then 21 else 20
abbrev outer (countsInside : Bool) : Nat := if countsInside then 40 else 41

theorem textualCase (p : Nat) :
    ((words.drop 1).take 6 = ["ההיכל", "מאה", "על", "מאה", "ברום", "מאה"] ∧
     (words.drop 16).take 5 = ["וארכו", "ארבעים", "אמה", "ואמה", "טרקסין"] ∧
     (words.drop 31).take 3 = ["וכותל", "התא", "חמש"]) ∧
    (spanWith p = 100 ↔ p = 1) := by
  refine ⟨by decide, ?_⟩
  unfold spanWith; omega

theorem consequence (b : Bool) :
    ((words.drop 34).take 6 = ["אלא", "קדושתיה", "אי", "כלפנים", "אי", "כלחוץ"]) ∧
    (inner b + outer b = 61 ∧ inner b ≠ inner (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheOneCubitBetweenTheChambers
