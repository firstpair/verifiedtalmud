import VerifiedTalmud.Catalog

namespace Talmud.TableAtBothEnds
open Catalog

/- SOURCE: Shabbat 119b:4.
MODELING: Eleazar addresses Friday evening and Hanina the end of Sabbath. Test a hypothetical minimum greater than the cited olive, measured in common units. No inference for less than one olive. -/

def eve (p : Person) (need : Nat) := p=«rabbi-elazar-b-pedat» ∧ 1≤need

def later (need : Nat) := 1≤need

def cutoff (need : Nat) (threshold : Nat) := threshold≤need

theorem counterexampleRange (need : Nat) (threshold : Nat) : eve «rabbi-elazar-b-pedat» need ∧ later need ∧ ¬cutoff need threshold ↔ 1≤need ∧ need<threshold := by
  unfold eve later cutoff at *
  grind

theorem largestAdmissibleMinimum (threshold : Nat) : (∀ n : Nat, eve «rabbi-elazar-b-pedat» n → cutoff n threshold) ↔ threshold≤1 := by
  unfold eve cutoff
  constructor
  · intro h
    have := h 1
    grind
  · grind

end Talmud.TableAtBothEnds
