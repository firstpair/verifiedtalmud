import VerifiedTalmud.Catalog
/-! 53a:1–3. The flag marks a cat rather than a weasel; prey 0 is birds, 1 kids and lambs, 2 large lambs. The answer that even a weasel claws refers to birds, which either one renders tereifa. The flag and prey codes are as before. A cat claws kids and lambs but a weasel does not, and even a cat does not claw large lambs. -/
namespace Talmud.CatAndWeaselClawing
open Catalog

def paragraph1 : List String := ["יש", "דרוסה", "לחתול", "או", "אין", "דרוסה", "לחתול", "א\"ל", "אף", "לחולדה", "יש", "דרוסה", "יש", "דרוסה", "לחולדה", "או", "אין", "דרוסה", "לחולדה", "א\"ל", "אף", "לחתול", "אין", "דרוסה"]
def paragraph2 : List String := ["לחתול", "ולחולדה", "יש", "להן", "דרוסה", "או", "אין", "להן", "דרוסה", "א\"ל", "לחתול", "יש", "דרוסה", "לחולדה", "אין", "דרוסה"]
def paragraph3 : List String := ["ול\"ק", "הא", "דא\"ל", "אף", "לחולדה", "יש", "דרוסה", "בעופות", "הא", "דא\"ל", "אף", "לחתול", "אין", "דרוסה", "באימרי", "רברבי", "הא", "דא\"ל", "לחתול", "יש", "דרוסה", "לחולדה", "אין", "דרוסה", "בגדיים", "וטלאים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev renders (cat : Bool) (prey : Nat) : Bool := if prey = 0 then true else if prey = 1 then cat else false

theorem textualCase (c : Bool) :
    ((words.drop 8).take 4 = ["אף", "לחולדה", "יש", "דרוסה"]) ∧
    (renders c 0 = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 64).take 2 = ["בגדיים", "וטלאים"]) ∧
    (renders true 1 = true ∧ renders false 1 = false ∧ renders true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CatAndWeaselClawing
