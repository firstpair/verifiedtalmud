import VerifiedTalmud.Catalog

namespace Talmud.JointOffering
open Catalog
set_option autoImplicit false

def joint (p : Person) (s a : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬s ∧ a

theorem single (s a : Prop) (x : joint «rabbi-yose-b-chalafta» s a) : ¬joint «rabbi-yose-b-chalafta» (¬s) a ∧ ¬joint «rabbi-yose-b-chalafta» s (¬a) := by
  unfold joint at *
  grind

theorem split (s a : Prop) (x : s ↔ ¬a) : (joint «rabbi-yose-b-chalafta» s a ↔ ¬s) ∧ (joint «rabbi-yose-b-chalafta» s a ↔ a) := by
  unfold joint at *
  grind

end Talmud.JointOffering
