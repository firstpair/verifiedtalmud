import VerifiedTalmud.Catalog

namespace Talmud.WheatBlessing
open Catalog
set_option autoImplicit false

def evidence (c t b g : Prop) := (c ∧ ¬b ∧ (¬t ∧ ¬g → b))

theorem persistent (c t b g : Prop) (h : evidence c t b g) (x : ¬g) : t ∧ ¬(c → ¬t) := by
  unfold evidence at *
  grind

theorem limit (c t b : Prop) : (evidence c t b True ∧ evidence c (¬t) b True) ↔ c ∧ ¬b := by
  unfold evidence at *
  grind

end Talmud.WheatBlessing
