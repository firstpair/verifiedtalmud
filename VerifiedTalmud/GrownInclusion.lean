import VerifiedTalmud.Catalog

namespace Talmud.GrownInclusion
open Catalog
set_option autoImplicit false

def readings (p : Person) (y b a : Prop) := p=«rabbi-meir» ∧ ((b ↔ a ∧ y))

theorem gap (y b a : Prop) (h : readings «rabbi-meir» y b a) : (a ∧ ¬b) ↔ (a ∧ ¬y) := by
  unfold readings at *
  grind

theorem counterpart (b : Prop) (h : readings «rabbi-meir» False b True) : ¬b ∧ ¬readings «rabbi-meir» True b True := by
  unfold readings at *
  grind

end Talmud.GrownInclusion
