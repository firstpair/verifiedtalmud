import VerifiedTalmud.Catalog

namespace Talmud.LargerLocality
open Catalog

/- SOURCE: Bava Batra 23b:2–4.
MODELING: Test Zeira’s proposed counterexample to the priority of majority. Compare two accessible local populations, with the world at large a separate potential majority unless screened by mountains. Assume the nearer town is fixed. -/

def challenge (p : Person) (nearest : Nat) (rival : Nat) (isolated : Prop) := p=«rav-zera» ∧ (nearest<rival ∨ ¬isolated)

def reply (nearest : Nat) (rival : Nat) (isolated : Prop) := rival≤nearest ∧ isolated

theorem whyBothQualificationsMatter (nearest : Nat) (rival : Nat) (isolated : Prop) : rival≤nearest → (challenge «rav-zera» nearest rival isolated ↔ ¬isolated) := by
  unfold challenge at *
  grind

theorem populationMargin (nearest : Nat) (rival : Nat) (isolated : Prop) : reply nearest rival isolated → ∀ n : Nat, challenge «rav-zera» nearest (rival+n) isolated ↔ nearest-rival<n := by
  unfold challenge reply at *
  grind

end Talmud.LargerLocality
