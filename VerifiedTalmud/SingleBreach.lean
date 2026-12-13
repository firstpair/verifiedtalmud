import VerifiedTalmud.Catalog

namespace Talmud.SingleBreach
open Catalog

/- SOURCE: Eruvin 94a:24–25.
MODELING: Examine the initial width-only objection under Rav’s at-most-ten reading. Compare a single breach with two positive portions of the same width. This does not resolve the subsequent geometry. -/

def entrance (p : Person) (w : Nat) := p=rav ∧ w≤10

theorem parts (a b : Nat) (h : entrance rav (a+b)) : entrance rav a ∧ entrance rav b := by
  unfold entrance at *
  grind

theorem realizable (n : Nat) (h : 10<n) : (∃ a b, entrance rav a ∧ entrance rav b ∧ n=a+b) ↔ n≤20 := by
  constructor
  · unfold entrance; grind
  · intro k; exact ⟨10,n-10,by unfold entrance; grind⟩

end Talmud.SingleBreach
