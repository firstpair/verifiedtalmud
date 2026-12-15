import VerifiedTalmud.Catalog
/-! 24b:10. Read all vessels in the contrast as the other vessels. The first case is pure in earthenware and the second reverses this. Compare two observations. The outcome agrees precisely when both coordinates change or both stay fixed. -/
namespace Talmud.TheReversedVesselClassifications
open Catalog

def words : List String := ["מתני׳", "טהור", "בכלי", "חרש", "טמא", "בכל", "הכלים", "טהור", "בכל", "הכלים", "טמא", "בכלי", "חרש:"]

abbrev impure79 (earthenware firstCase : Bool) := earthenware != firstCase

theorem textualCase (c : Bool) :
    ((words.drop 1).take 6 = ["טהור", "בכלי", "חרש", "טמא", "בכל", "הכלים"] ∧
     (words.drop 7).take 6 = ["טהור", "בכל", "הכלים", "טמא", "בכלי", "חרש:"]) ∧
    (impure79 true c = !impure79 false c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b c d : Bool) :
    ((words.drop 1).take 3 = ["טהור", "בכלי", "חרש"] ∧
     (words.drop 10).take 3 = ["טמא", "בכלי", "חרש:"]) ∧
    (impure79 a b = impure79 c d ↔ (a = c ↔ b = d)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.TheReversedVesselClassifications
