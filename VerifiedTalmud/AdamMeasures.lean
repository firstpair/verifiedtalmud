import VerifiedTalmud.Catalog

namespace Talmud.AdamMeasures
open Catalog

/- SOURCE: Sanhedrin 38b:7–8.
MODELING: Treat the two images as measurements of one initial extent, followed by diminution. No physical cosmology is inferred. -/

def span (p : Person) (initial : Nat) (horizontal : Nat) (later : Nat) := p=rav ∧ initial=horizontal ∧ later<initial

def height (p : Person) (initial : Nat) (vertical : Nat) (later : Nat) := p=«rabbi-elazar-b-pedat» ∧ initial=vertical ∧ later<initial

theorem reconciliation (initial : Nat) (horizontal : Nat) (vertical : Nat) (later : Nat) : span rav initial horizontal later → (height «rabbi-elazar-b-pedat» initial vertical later ↔ horizontal=vertical) := by
  unfold span height at *
  grind

theorem commonDecrement (initial : Nat) (horizontal : Nat) (vertical : Nat) (later : Nat) : span rav initial horizontal later → height «rabbi-elazar-b-pedat» initial vertical later → horizontal-later=vertical-later ∧ 0<vertical-later := by
  unfold span height at *
  grind

end Talmud.AdamMeasures
