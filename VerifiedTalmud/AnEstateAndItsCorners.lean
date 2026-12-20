import VerifiedTalmud.Catalog
/-! 62a:1, 62a:6. Compare the last two formulations across the page break. In these four examples both include fields and orchards. The final wording adds houses and enslaved people. Take an L marking two sides of a rectangle. Double areas to avoid fractions. The diagonal triangle and the full rectangle differ whenever the rectangle has positive area. The passage leaves the legal choice open. -/
namespace Talmud.AnEstateAndItsCorners
open Catalog

def paragraph1 : List String := ["ואי", "אמר", "ליה", "נכסי", "אפילו", "בתי", "ועבדי"]
def paragraph6 : List String := ["איבעיא", "להו", "סיים", "לו", "את", "הקרנות", "מהו", "כמין", "גאם", "מהו"]
def context61bp12 : List String := ["ואי", "א\"ל", "ארעתא", "סתמא", "מיעוט", "ארעתא", "שתים", "ואי", "א\"ל", "כל", "ארעתא", "כל", "ארעתא", "דאית", "ליה", "לבר", "מבוסתני", "ופרדיסי", "ואי", "א\"ל", "זיהרא", "אפילו", "בי", "בוסתני", "ופרדיסי", "לבר", "מבתי", "ועבדי"]
def context62bp1 : List String := ["בסירוגין", "מהו", "תיקו"]
def words : List String := paragraph1 ++ paragraph6

inductive Asset where
  | field | orchard | house | servant
  deriving DecidableEq
def sold (estate : Bool) : Asset → Bool
  | .house | .servant => estate
  | _ => true
def twiceTriangle (a b : Nat) := a*b

theorem scope (x : Asset) :
    ((context61bp12.drop 25).take 3 = ["לבר", "מבתי", "ועבדי"] ∧
     (words.drop 0).take 7 = ["ואי", "אמר", "ליה", "נכסי", "אפילו", "בתי", "ועבדי"]) ∧
    ((sold true x ≠ sold false x ↔ x = .house ∨ x = .servant)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem gamma (a b : Nat) :
    ((context62bp1.drop 0).take 3 = ["בסירוגין", "מהו", "תיקו"] ∧
     (words.drop 9).take 8 = ["סיים", "לו", "את", "הקרנות", "מהו", "כמין", "גאם", "מהו"]) ∧
    (0 < a*b → twiceTriangle a b < 2*(a*b)) := by
  refine ⟨by decide, ?_⟩
  unfold twiceTriangle
  omega

end Talmud.AnEstateAndItsCorners
