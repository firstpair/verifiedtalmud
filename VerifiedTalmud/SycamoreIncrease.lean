import VerifiedTalmud.Catalog
/-! 109a:2. Short tenancy only. Distinguish the timber from the value of growth. -/
namespace Talmud.SycamoreIncrease
open Catalog

def entitled (p : Person) (timber increment : Prop) :=
  ¬ timber ∧ (increment ↔ p = «abaye»)

theorem commonExclusion (t g : Prop) : entitled «abaye» t g ∨ entitled «rava» t g ↔ ¬ t := by
  have h : «rava» ≠ «abaye» := by decide
  simp [entitled,h]
  grind

theorem incompatible (t g : Prop) : ¬ (entitled «abaye» t g ∧ entitled «rava» t g) := by
  have h : «rava» ≠ «abaye» := by decide
  simp [entitled,h]
  grind

end Talmud.SycamoreIncrease
