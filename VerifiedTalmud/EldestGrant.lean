import VerifiedTalmud.Catalog
/-! 142b:9. Only the additional gift to the older child alongside the sons, not ordinary inheritance. -/
namespace Talmud.EldestGrant
open Catalog

def extra (p : Person) (gets : Prop) :=
  (p = «rabbi-yirmeyah» ∧ gets) ∨ ((p = «rabbi-abahu» ∨ p = «rabbi-hanina-b-pappa1») ∧ ¬ gets)

theorem consensus (g : Prop) : extra «rabbi-abahu» g ↔ extra «rabbi-hanina-b-pappa1» g := by
  have h : «rabbi-abahu» ≠ «rabbi-yirmeyah» := by decide
  have k : «rabbi-hanina-b-pappa1» ≠ «rabbi-yirmeyah» := by decide
  simp [extra,h,k]

theorem opposite (g : Prop) : extra «rabbi-yirmeyah» g ↔ ¬ extra «rabbi-hanina-b-pappa1» g := by
  have h : «rabbi-yirmeyah» ≠ «rabbi-abahu» := by decide
  have k : «rabbi-hanina-b-pappa1» ≠ «rabbi-yirmeyah» := by decide
  simp [extra,h,k,Ne.symm k]

end Talmud.EldestGrant
