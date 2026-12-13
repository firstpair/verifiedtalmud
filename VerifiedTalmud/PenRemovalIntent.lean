import VerifiedTalmud.Catalog
/-! 6:1:1,5. Only the robbers’ liability for subsequent damage is tested. Distinguish a breach from taking the flock out. -/
namespace Talmud.PenRemovalIntent
open Catalog

def charged (p : Person) (take steal : Bool) := p = «rav-hoshaya» ∧ take = true ∧ steal = true
theorem scope (t s : Bool) : (t = true ∧ ¬ charged «rav-hoshaya» t s) ↔ t = true ∧ s = false := by
  cases t <;> cases s <;> simp [charged]
theorem material (t : Bool) :
    (charged «rav-hoshaya» t true ↔ charged «rav-hoshaya» t false) ↔ t = false := by
  cases t <;> simp [charged]

end Talmud.PenRemovalIntent
