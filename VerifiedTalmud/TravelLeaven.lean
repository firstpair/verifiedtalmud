import VerifiedTalmud.Catalog

namespace Talmud.TravelLeaven
open Catalog

/- SOURCE: Pesachim 6a:13–16.
MODELING: The near flag means within the thirty-day window, leaving its exact boundary unspecified. Return means the relevant intention to return. Compare Abaye’s initial qualification of the later departures with Rava’s qualification of earlier ones. -/

def remove (p : Person) (near returning : Prop) :=
  (p=abaye ∧ near ∧ returning) ∨ (p=rava ∧ (near ∨ returning))

theorem gap (n r : Prop) : (remove rava n r ∧ ¬remove abaye n r) ↔ ¬(n ↔ r) := by
  have h : rava ≠ abaye := by decide
  unfold remove; grind

theorem sensitivity (n : Prop) : (remove abaye n True ∧ ¬remove abaye n False) ↔ ¬(remove rava n True ∧ ¬remove rava n False) := by
  have h : rava ≠ abaye := by decide
  unfold remove; grind

end Talmud.TravelLeaven
