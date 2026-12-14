import VerifiedTalmud.Catalog

namespace Talmud.CrustDeadlines
open Catalog

/- SOURCE: Shabbat 19b:6.
MODELING: Compare the stated bread thresholds, taking the order suggested by the translation conditionally. -/

def general (surface : Nat) (remaining : Nat) := surface≤remaining

def specific (p : Person) (bottom : Nat) (remaining : Nat) := p=Person.eliezer ∧ bottom≤remaining

theorem extraInterval (surface : Nat) (bottom : Nat) (remaining : Nat) : specific Person.eliezer bottom remaining ∧ ¬general surface remaining ↔ bottom≤remaining ∧ remaining<surface := by
  unfold general specific at *
  grind

theorem readinessMargin (surface : Nat) (bottom : Nat) (remaining : Nat) : specific Person.eliezer bottom remaining → ¬general surface remaining → general surface (remaining+(surface-bottom)) ∧ specific Person.eliezer bottom (remaining+(surface-bottom)) := by
  unfold general specific at *
  grind

end Talmud.CrustDeadlines
