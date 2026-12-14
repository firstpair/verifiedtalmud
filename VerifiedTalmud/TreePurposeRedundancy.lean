import VerifiedTalmud.Catalog

namespace Talmud.TreePurposeRedundancy
open Catalog
set_option autoImplicit false

def inference (p : Person) (a b t f : Prop) := p=«rabbi-yonah» ∧ ((a → t) ∧ (b → t) ∧ (t → f))

theorem either (a b t f : Prop) (x : inference «rabbi-yonah» a b t f) (y : a ∨ b) : t ∧ f := by
  unfold inference at *
  grind

theorem separate : inference «rabbi-yonah» True False True True ∧ inference «rabbi-yonah» False True True True ∧ ¬inference «rabbi-yonah» False True True False := by
  unfold inference at *
  grind

end Talmud.TreePurposeRedundancy
