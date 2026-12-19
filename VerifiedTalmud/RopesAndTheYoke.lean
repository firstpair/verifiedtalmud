import VerifiedTalmud.Catalog
/-! 70a:1. For a tree other than a palm the judges of the Exile look to whether the yoke bends it down. The need for a climbing rope does not change this test. Apply Rav’s climbing criterion to palms. The two tests would give opposite answers precisely when rope and bending coincide, but here they govern different classes. -/
namespace Talmud.RopesAndTheYoke
open Catalog

def words : List String := ["ודייני", "גולה", "אמרי", "כל", "שהעול", "כובשו", "לא", "הוי", "שיור", "כל", "שאין", "העול", "כובשו", "הוי", "שיור", "ולא", "פליגי", "הא", "בדיקלי", "הא", "באילני"]

def context69bp7 : List String := ["אמר", "רב", "כל", "שעולין", "לו", "בחבל", "הוי", "שיור", "כל", "שאין", "עולין", "לו", "בחבל", "לא", "הוי", "שיור"]
def retained (palm rope bends : Bool) := if palm then rope else !bends
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context69bp7.drop 0).take 8 = ["אמר", "רב", "כל", "שעולין", "לו", "בחבל", "הוי", "שיור"]) else
  false

theorem textualCase (r b : Bool) :
    ((words.drop 0).take 9 = ["ודייני", "גולה", "אמרי", "כל", "שהעול", "כובשו", "לא", "הוי", "שיור"] ∧
     (words.drop 9).take 6 = ["כל", "שאין", "העול", "כובשו", "הוי", "שיור"]) ∧
    (retained false r b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem consequence (r b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 15).take 6 = ["ולא", "פליגי", "הא", "בדיקלי", "הא", "באילני"]) ∧
    (retained true r b = r ∧ (retained true r b ≠ retained false r b ↔ r = b)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.RopesAndTheYoke
