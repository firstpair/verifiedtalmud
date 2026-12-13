import VerifiedTalmud.Catalog

namespace Talmud.AdultCriterion
open Catalog
set_option autoImplicit false

def ages (p : Person) (m f a b : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((a ↔ m) ∧ (b ↔ m ∧ f))

theorem distinguish (m f a b : Prop) (x : ages «rabbi-yose-b-chalafta» m f a b) : (a ∧ ¬b) ↔ m ∧ ¬f := by
  unfold ages at *
  grind

theorem change (m f a b c d : Prop) (x : ages «rabbi-yose-b-chalafta» m f a b) (y : ages «rabbi-yose-b-chalafta» m (¬f) c d) : (a ↔ c) ∧ ((b ↔ d) ↔ ¬m) := by
  unfold ages at *
  grind

end Talmud.AdultCriterion
