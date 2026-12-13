import VerifiedTalmud.Catalog

namespace Talmud.RecognitionTrust
open Catalog
set_option autoImplicit false

def trust (p : Person) (k e r : Prop) := p=«mar-zutra» ∧ ((k → r) ∧ (e → ¬r))

theorem inconsistent (k e r : Prop) (h : trust «mar-zutra» k e r) : ¬(k ∧ e) ∧ (r → ¬e) := by
  unfold trust at *
  grind

theorem unknown (k e : Prop) : (trust «mar-zutra» k e True ∧ trust «mar-zutra» k e False) ↔ ¬k ∧ ¬e := by
  unfold trust at *
  grind

end Talmud.RecognitionTrust
