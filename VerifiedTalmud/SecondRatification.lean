import VerifiedTalmud.Catalog

namespace Talmud.SecondRatification
open Catalog
set_option autoImplicit false

def active (p : Person) (r s : Prop) := p=«rava» ∧ (r ↔ s)

theorem switch (r s : Prop) (a : active «rava» r s) : active «rava» (¬r) (¬s) ∧ ¬active «rava» (¬r) s := by
  unfold active at *
  grind

theorem rule (r s : Prop) (a : active «rava» r s) : (¬r ∨ s) ∧ ¬(¬r ∧ s) ∧ (¬s → ¬r) := by
  unfold active at *
  grind

end Talmud.SecondRatification
