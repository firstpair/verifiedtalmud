import VerifiedTalmud.Catalog
/-! 67b:12–13. The flag marks the singular verb; 0 is slaughter, 1 sale. Without it one might think two must be stolen and slaughtered; “and slaughtered it” is singular. “And sold it” is likewise singular. -/
namespace Talmud.SlaughteredItInTheSingular
open Catalog

def paragraph12 : List String := ["אי", "כתב", "רחמנא", "הכי", "הוה", "אמינא", "עד", "דגניב", "תרי", "וטבח", "להו", "וטבחו", "כתיב", "לחד"]
def paragraph13 : List String := ["ואימא", "עד", "דגניב", "תרוייהו", "ומזבין", "להו", "ומכרו", "כתיב", "לחד"]

def words : List String := paragraph12 ++ paragraph13
abbrev animalsNeeded (singularVerb : Bool) (act : Nat) : Nat := if singularVerb then 1 else 2

theorem textualCase  :
    ((words.drop 6).take 8 = ["עד", "דגניב", "תרי", "וטבח", "להו", "וטבחו", "כתיב", "לחד"]) ∧
    (animalsNeeded true 0 = 1 ∧ animalsNeeded false 0 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 3 = ["ומכרו", "כתיב", "לחד"]) ∧
    (animalsNeeded true 1 = 1 ∧ animalsNeeded false 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteredItInTheSingular
