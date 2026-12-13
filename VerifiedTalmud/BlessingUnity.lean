import VerifiedTalmud.Catalog

namespace Talmud.BlessingUnity
open Catalog
set_option autoImplicit false

def recalled (p : Person) (w r : Prop) := p=«rabbi-avina» ∧ (¬w ∧ r)

theorem distinction (w r : Prop) (h : recalled «rabbi-avina» w r) : ¬(r → w) ∧ ¬(¬w → ¬r) := by
  unfold recalled at *
  grind

theorem unified (w r : Prop) (h : recalled «rabbi-avina» w r) (f : Prop → Prop) (x : f True ↔ w) : ¬(f True ↔ r) := by
  unfold recalled at *
  grind

end Talmud.BlessingUnity
