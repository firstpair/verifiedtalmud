import VerifiedTalmud.Catalog
/-! 25a:1. The preceding report in Rav’s name concerns removing hair for proper slaughter of a non-sacred animal on a Festival. The closing word gives permission. The scope is confined to the stated parallel case. None leaves other combinations undecided by this fragment. -/
namespace Talmud.ThePermissionCompletingTheFestivalReport
open Catalog

def words : List String := ["מותר"]

abbrev reported555 (ordinary festival : Bool) : Option Bool := if ordinary && festival then some true else none

theorem textualCase  :
    ((words.drop 0).take 1 = ["מותר"]) ∧
    (reported555 true true = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o f : Bool) :
    ((words.drop 0).take 1 = ["מותר"]) ∧
    ((reported555 o f).isSome = true ↔ o = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.ThePermissionCompletingTheFestivalReport
