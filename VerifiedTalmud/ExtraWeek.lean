import VerifiedTalmud.Catalog

namespace Talmud.ExtraWeek
open Catalog

/- SOURCE: Niddah 54b:2–5.
MODELING: Model Pappa's possible shorter initial period under a fourteen-day precaution with seven additional clear days. Do not generalize to a certain longer birth period. -/

def shortCase (p : Person) (span : Nat) (prior : Nat) (days : Nat) := p=«rav-pappa» ∧ span=14 ∧ prior=7 ∧ days=span-prior

theorem independentCoverage (span : Nat) (prior : Nat) (days : Nat) : shortCase «rav-pappa» span prior days → days=7 ∧ prior+days=span := by
  unfold shortCase at *
  grind

theorem necessityOfTheShorterPossibility (span : Nat) (prior : Nat) (days : Nat) : shortCase «rav-pappa» span prior days → ∀ n : Nat, prior<n → span-n<7 := by
  unfold shortCase at *
  grind

end Talmud.ExtraWeek
