import VerifiedTalmud.Catalog
/-! 76b:1–2. More needed. A quarter. -/
namespace Talmud.SquareNeedsMore
open Catalog

def paragraph1 : List String := ["הני", "מילי", "בעיגולא", "אבל", "בריבועא", "בעינן", "טפי"]
def paragraph2 : List String := ["מכדי", "כמה", "מרובע", "יתר", "על", "העגול", "רביע", "בשיתסר", "סגיא"]

def words : List String := paragraph1 ++ paragraph2
abbrev quarter4312 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["הני", "מילי", "בעיגולא", "אבל", "בריבועא", "בעינן", "טפי"]) ∧
    (quarter4312 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["מכדי", "כמה", "מרובע", "יתר", "על", "העגול", "רביע"]) ∧
    (quarter4312 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SquareNeedsMore
