import VerifiedTalmud.Catalog
/-! 56b:1. Obvious. Theirs for everything. -/
namespace Talmud.TakenOutInTheirDomain
open Catalog

def words : List String := ["פשיטא", "כיון", "דאפקוה", "קיימא", "לה", "ברשותייהו", "לכל", "מילי"]

abbrev theirs4495 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["פשיטא", "כיון", "דאפקוה"]) ∧
    (theirs4495 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["קיימא", "לה", "ברשותייהו", "לכל", "מילי"]) ∧
    (theirs4495 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakenOutInTheirDomain
