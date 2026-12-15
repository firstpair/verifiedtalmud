import VerifiedTalmud.Catalog
/-! 8a:7–10. Measure height in whole handbreadths. Assume the public heap is stable and the other conditions are met. Model the presumption that public boundaries endure. For a private boundary vary whether removal or building is expected. -/
namespace Talmud.PublicAndPrivateBoundariesInTheAlley
open Catalog

def paragraph7 : List String := ["איסור", "לא", "אמר", "בה", "דהא", "קיימי", "מחיצות", "היתר", "לא", "אמר", "בה", "חיישינן", "שמא", "תינטל", "אשפה", "ויעלה", "הים", "שרטון"]
def paragraph8 : List String := ["ומי", "חיישינן", "שמא", "תינטל", "אשפה", "והתנן", "אשפה", "ברשות", "הרבים", "גבוה", "י'", "טפחים", "חלון", "שעל", "גבה", "זורקין", "לה", "בשבת"]
def paragraph9 : List String := ["אלמא", "שני", "בין", "אשפה", "דרבים", "לאשפה", "דיחיד"]
def paragraph10 : List String := ["הכא", "נמי", "שני", "בין", "רחבה", "דרבים", "לרחבה", "דיחיד"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev reliable (publicUse changeLikely : Bool) := publicUse || !changeLikely
abbrev usable (height : Nat) (stable : Bool) := 10 ≤ height ∧ stable = true

theorem textualCase (h : Nat) :
    ((words.drop 24).take 12 = ["אשפה", "ברשות", "הרבים", "גבוה", "י'", "טפחים", "חלון", "שעל", "גבה", "זורקין", "לה", "בשבת"]) ∧
    (usable (h+1) true ↔ 9 ≤ h) := by
  refine ⟨by decide, ?_⟩
  simp [usable] <;> omega

theorem consequence (c : Bool) :
    ((words.drop 37).take 6 = ["שני", "בין", "אשפה", "דרבים", "לאשפה", "דיחיד"] ∧
     (words.drop 45).take 6 = ["שני", "בין", "רחבה", "דרבים", "לרחבה", "דיחיד"]) ∧
    ((reliable true c ≠ reliable false c) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PublicAndPrivateBoundariesInTheAlley
