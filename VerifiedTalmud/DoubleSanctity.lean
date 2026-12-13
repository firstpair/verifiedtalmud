import VerifiedTalmud.Catalog

namespace Talmud.DoubleSanctity
open Catalog
set_option autoImplicit false

def readings (p : Person) (e w : Prop) := p=«rav» ∧ (e ∧ ¬w)

theorem objection (e w : Prop) (x : readings «rav» e w) : ¬(e ↔ w) ∧ ¬(e → w) := by
  unfold readings at *
  grind

theorem resolution (e w s : Prop) (x : readings «rav» e w) : ((s → (e ↔ w)) ↔ ¬s) := by
  unfold readings at *
  grind

end Talmud.DoubleSanctity
