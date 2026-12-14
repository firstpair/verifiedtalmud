import VerifiedTalmud.Catalog

namespace Talmud.IntentAndAgency
open Catalog
set_option autoImplicit false

def challenge (p : Person) (e c a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((c ↔ ¬e) ∧ (c ∧ a → b))

theorem ordinary (e c a b : Prop) (x : challenge «rabbi-yochanan-b-napacha» e c a b) (h : ¬e ∧ ¬b) : c ∧ ¬a := by
  unfold challenge at *
  grind

theorem exceptional (a : Prop) : challenge «rabbi-yochanan-b-napacha» True False a False ∧ (challenge «rabbi-yochanan-b-napacha» False True a False ↔ ¬a) := by
  unfold challenge at *
  grind

end Talmud.IntentAndAgency
