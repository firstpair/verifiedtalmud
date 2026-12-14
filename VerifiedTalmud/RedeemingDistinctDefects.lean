import VerifiedTalmud.Catalog

namespace Talmud.RedeemingDistinctDefects
open Catalog
set_option autoImplicit false

def cases (p : Person) (h u r : Prop) := p=«amemar» ∧ (u ∧ (r ↔ h))

theorem distinguish (h u r : Prop) (x : cases «amemar» h u r) : (¬r ↔ ¬h) ∧ ¬cases «amemar» (¬h) u r := by
  unfold cases at *
  grind

theorem common (h : Prop) : (cases «amemar» h True True ∨ cases «amemar» h True False) ∧ ¬cases «amemar» h False h := by
  unfold cases at *
  grind

end Talmud.RedeemingDistinctDefects
