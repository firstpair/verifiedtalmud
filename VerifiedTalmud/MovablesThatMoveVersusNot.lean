import VerifiedTalmud.Catalog
/-! 12b:1–2. Not needed. Moving versus not. -/
namespace Talmud.MovablesThatMoveVersusNot
open Catalog

def paragraph1 : List String := ["הא", "קיימא", "לן", "דלא", "בעינן", "צבורין"]
def paragraph2 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "שאני", "מטלטלי", "דניידי", "ממטלטלי", "דלא", "ניידי"]

def words : List String := paragraph1 ++ paragraph2
abbrev piled3968 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["הא", "קיימא", "לן", "דלא", "בעינן", "צבורין"]) ∧
    (piled3968 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["שאני", "מטלטלי", "דניידי", "ממטלטלי", "דלא", "ניידי"]) ∧
    (piled3968 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MovablesThatMoveVersusNot
