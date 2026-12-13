import VerifiedTalmud.Catalog
/-! 14a:5–7. DISTINCTION Compare shared use with the case described as belonging to neither, in the cited formulation before further interpretation. Liability in half-damage units. -/
namespace Talmud.YardLiability
open Catalog

def amount (p : Person) (joint horn warned : Bool) :=
  if p ≠ «rabbi-shimon-b-elazar» then 0 else if horn then if warned then 2 else 1 else if joint then 0 else 2

theorem premises (h w : Bool) :
    amount «rabbi-shimon-b-elazar» true h w = amount «rabbi-shimon-b-elazar» false h w ↔ h = true := by
  cases h <;> cases w <;> decide

theorem status (j h : Bool) :
    amount «rabbi-shimon-b-elazar» j h false < amount «rabbi-shimon-b-elazar» j h true ↔ h = true := by
  cases j <;> cases h <;> decide

end Talmud.YardLiability
