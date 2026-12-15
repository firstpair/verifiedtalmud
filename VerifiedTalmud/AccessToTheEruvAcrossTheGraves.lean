import VerifiedTalmud.Catalog
/-! 27a:1. Model this specific route as requiring a protective separation, the ability to reach the place, and the ability to eat there. Fix the two remaining capabilities. The comparison leaves other routes open. -/
namespace Talmud.AccessToTheEruvAcrossTheGraves
open Catalog

def words : List String := ["מפני", "שיכול", "לחוץ", "ולילך", "ולאכול:"]

abbrev accessible (barrier crosses eats : Bool) := barrier && crosses && eats

theorem textualCase (b c e : Bool) :
    ((words.drop 0).take 5 = ["מפני", "שיכול", "לחוץ", "ולילך", "ולאכול:"]) ∧
    (accessible b c e = true ↔ b = true ∧ c = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> cases e <;> decide

theorem consequence (c e : Bool) :
    ((words.drop 2).take 3 = ["לחוץ", "ולילך", "ולאכול:"]) ∧
    (accessible true c e ≠ accessible false c e ↔ c = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.AccessToTheEruvAcrossTheGraves
