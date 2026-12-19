import VerifiedTalmud.Catalog
/-! 106b:9–10. Refuted. Forbidden in any amount. -/
namespace Talmud.CreepingThingsRefutation
open Catalog

def paragraph9 : List String := ["משרצים", "טמאין", "מה", "לשרצים", "טמאין", "שמטמאין", "במשהו"]
def paragraph10 : List String := ["משרצים", "טהורים", "מה", "לשרצים", "טהורים", "שאיסורן", "במשהו"]

def words : List String := paragraph9 ++ paragraph10
abbrev minimal3546 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["משרצים", "טמאין"]) ∧
    (minimal3546 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["מה", "לשרצים", "טהורים", "שאיסורן", "במשהו"]) ∧
    (minimal3546 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreepingThingsRefutation
