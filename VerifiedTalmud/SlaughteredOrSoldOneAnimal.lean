import VerifiedTalmud.Catalog
/-! 67b:14–15. “And slaughtered it or sold it”: one stolen animal slaughtered or sold suffices. The numbers are animals stolen and slaughtered or sold. One might have said he pays only after stealing both and slaughtering one while leaving the other; the verse rules that out. -/
namespace Talmud.SlaughteredOrSoldOneAnimal
open Catalog

def paragraph14 : List String := ["ואימא", "הוה", "אמינא", "עד", "דגניב", "תרי", "וטבח", "חד", "ומזבין", "חד", "או", "מכרו", "כתיב"]
def paragraph15 : List String := ["ואכתי", "הוה", "אמינא", "עד", "דגניב", "תרוייהו", "וטבח", "חד", "ומשייר", "חד", "או", "מזבין", "חד", "ומשייר", "חד"]

def words : List String := paragraph14 ++ paragraph15
abbrev liable (stolen disposed : Nat) : Bool := stolen ≥ 1 && disposed ≥ 1

theorem textualCase  :
    ((words.drop 10).take 3 = ["או", "מכרו", "כתיב"]) ∧
    (liable 1 1 = true ∧ liable 1 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["עד", "דגניב", "תרוייהו", "וטבח", "חד", "ומשייר", "חד"]) ∧
    (liable 2 1 = true ∧ liable 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteredOrSoldOneAnimal
