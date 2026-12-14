import VerifiedTalmud.Catalog

namespace Talmud.BrotherIdentityEvidence
open Catalog
set_option autoImplicit false

def proofRule (w r a f : Prop) := ((a ↔ w) ∧ (f ↔ w ∨ r))

theorem comparison (w r a f : Prop) (h : proofRule w r a f) : (a → f) ∧ ((f ∧ ¬a) ↔ r ∧ ¬w) := by
  unfold proofRule at *
  grind

theorem consensus (w r a f : Prop) (h : proofRule w r a f) : ((a ↔ f) ↔ (r → w)) := by
  unfold proofRule at *
  grind

end Talmud.BrotherIdentityEvidence
