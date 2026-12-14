import VerifiedTalmud.Catalog

namespace Talmud.WheatAndFlax
open Catalog
set_option autoImplicit false

def household (p : Person) (w f a b : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((a → w) ∧ (b → f))

theorem both (w f a b : Prop) (x : household «rabbi-yose-b-chalafta» w f a b) : (a ∧ b → w ∧ f) ∧ (¬w → ¬(a ∧ b)) := by
  unfold household at *
  grind

theorem partialUse : household «rabbi-yose-b-chalafta» True False True False ∧ household «rabbi-yose-b-chalafta» False True False True ∧ ¬household «rabbi-yose-b-chalafta» False False True True := by
  unfold household at *
  grind

end Talmud.WheatAndFlax
