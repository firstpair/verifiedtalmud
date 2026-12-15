import VerifiedTalmud.Catalog
/-! 30b:14. Represent location by corner and ring number within the stated arrangement. Both corners are northern. The afternoon position is northeast and the ring ordinal is shared. -/
namespace Talmud.TheSecondRingAtBothNorthernCorners
open Catalog

def words : List String := ["של", "שחר", "היה", "נשחט", "על", "קרן", "צפונית", "מערבית", "על", "טבעת", "שניה", "של", "בין", "הערבים", "היה", "נשחט", "על", "קרן", "מזרחית", "צפונית", "על", "טבעת", "שנייה"]

inductive Corner where | northwest | northeast deriving DecidableEq
abbrev place (morning : Bool) := (if morning then Corner.northwest else .northeast, 2)

theorem textualCase  :
    ((words.drop 0).take 11 = ["של", "שחר", "היה", "נשחט", "על", "קרן", "צפונית", "מערבית", "על", "טבעת", "שניה"]) ∧
    ((place true).1 = .northwest ∧ (place false).1 ≠ (place true).1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 11).take 12 = ["של", "בין", "הערבים", "היה", "נשחט", "על", "קרן", "מזרחית", "צפונית", "על", "טבעת", "שנייה"]) ∧
    ((place m).2 = 2 ∧ place false = (.northeast, 2)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheSecondRingAtBothNorthernCorners
