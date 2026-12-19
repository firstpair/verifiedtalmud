import VerifiedTalmud.Catalog
/-! 54b:1. The flag says whether it is smart. Exempt. -/
namespace Talmud.SmartOxExempt
open Catalog

def words : List String := ["הא", "שור", "שהוא", "פקח", "פטור"]

abbrev liable3854 (smart : Bool) : Bool := !smart

theorem textualCase  :
    ((words.drop 0).take 2 = ["הא", "שור"]) ∧
    (liable3854 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["שהוא", "פקח", "פטור"]) ∧
    (liable3854 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmartOxExempt
