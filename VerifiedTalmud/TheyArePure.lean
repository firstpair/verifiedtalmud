import VerifiedTalmud.Catalog
/-! 52b:1. Pure. Pure. -/
namespace Talmud.TheyArePure
open Catalog

def words : List String := ["טהורות"]

abbrev pure4132 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["טהורות"]) ∧
    (pure4132 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["טהורות"]) ∧
    (pure4132 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheyArePure
