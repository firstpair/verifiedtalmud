import VerifiedTalmud.Catalog

namespace Talmud.RemnantKnotLength
open Catalog

/- SOURCE: Menachot 39a:3–5.
MODELING: Use an abstract positive length needed for a knot. Rav's root-severance rule rules out zero. The reply to Rava supplies the stronger remnant criterion. -/

def rootTest (p : Person) (length : Nat) := p=rav ∧ 0<length

def enough (length : Nat) (knot : Nat) := knot≤length

theorem strongerCriterion (length : Nat) (knot : Nat) : 0<knot → (enough length knot → rootTest rav length) ∧ (rootTest rav length ∧ ¬enough length knot ↔ 0<length ∧ length<knot) := by
  unfold rootTest enough at *
  grind

theorem maximumAdditionalLoss (length : Nat) (knot : Nat) (removed : Nat) : 0<knot → enough length knot → (enough (length-removed) knot ↔ removed≤length-knot) := by
  unfold enough at *
  grind

end Talmud.RemnantKnotLength
