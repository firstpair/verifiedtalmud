import VerifiedTalmud.Catalog

namespace Talmud.WeddingSignEvidence
open Catalog
set_option autoImplicit false

def proofRoute (p : Person) (m v a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a ↔ m) ∧ (b ↔ v))

theorem difference (m v a b : Prop) (x : proofRoute «rabbi-yochanan-b-napacha» m v a b) : (a≠b ↔ m≠v) ∧ (a ∧ b → m ∧ v) := by
  unfold proofRoute at *
  grind

theorem veil (m v a b : Prop) (h : proofRoute «rabbi-yochanan-b-napacha» m v a b) (k : b) (l : ¬a) : v ∧ ¬m := by
  unfold proofRoute at *
  grind

end Talmud.WeddingSignEvidence
