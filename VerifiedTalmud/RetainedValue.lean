import VerifiedTalmud.Catalog

namespace Talmud.RetainedValue
open Catalog

/- SOURCE: Chullin 30a:5–8.
MODELING: Distinguish an animal's direct availability for the second Passover from persistence of its designated value. Abaye challenges the inference from loss of direct use to loss of designation. Limit the comparison to the proposed interim default. -/

def direct (deferred : Prop) (physical : Prop) (revoked : Prop) := deferred ∧ physical ∧ ¬revoked

def retention (p : Person) (deferred : Prop) (physical : Prop) (value : Prop) (revoked : Prop) := p=abaye ∧ deferred ∧ (physical ∨ value) ∧ ¬revoked

theorem valuePreservingException (deferred : Prop) (physical : Prop) (value : Prop) (revoked : Prop) : retention abaye deferred physical value revoked ∧ ¬direct deferred physical revoked ↔ deferred ∧ ¬physical ∧ value ∧ ¬revoked := by
  unfold direct retention at *
  grind

theorem revocationTest (deferred : Prop) (value : Prop) (revoked : Prop) : deferred → value → ((retention abaye deferred True value revoked ↔ ¬revoked) ∧ (retention abaye deferred False value revoked ↔ ¬revoked)) := by
  unfold retention at *
  grind

end Talmud.RetainedValue
