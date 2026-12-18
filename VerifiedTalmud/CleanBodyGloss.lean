import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49a:6. Treat the two glosses as separate tests, without inferring that either author permits the other action. -/
namespace Talmud.CleanBodyGloss
open Catalog

def passes (p : Person) (wind sleep : Bool) := if p = «abaye» then wind = false else sleep = false
def teacherAndExample : List Person := [«rabbi-yannai», «elisha-the-master-of-the-wings»]

theorem agreement (w s : Bool) : (teacherAndExample = [«rabbi-yannai», «elisha-the-master-of-the-wings»] ∧ teacherAndExample.Nodup) ∧
    ((passes «abaye» w s ↔ passes «rava» w s) ↔ w = s) := by
  refine ⟨by decide, ?_⟩
  have h : «rava» ≠ «abaye» := by decide
  cases w <;> cases s <;> simp [passes,h]
theorem joint (w s : Bool) : (passes «abaye» w s ∧ passes «rava» w s) ↔ (w || s) = false := by
  have h : «rava» ≠ «abaye» := by decide
  cases w <;> cases s <;> simp [passes,h]

end Talmud.CleanBodyGloss
