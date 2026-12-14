import VerifiedTalmud.Catalog

namespace Talmud.ReversingPractice
open Catalog

/- SOURCE: Ketubot 100a:9.
MODELING: Use strict temporal stages for Dimi's report of Rabbi's action. Contrast hypothetical reconsideration before application. -/

def report (p : Person) (issued : Nat) (objection : Nat) (reversal : Nat) := p=«rav-dimi» ∧ issued<objection ∧ objection<reversal

def earlier (issued : Nat) (reversal : Nat) := reversal≤issued

theorem actionBeforeRevision (issued : Nat) (objection : Nat) (reversal : Nat) : report «rav-dimi» issued objection reversal → ¬earlier issued reversal ∧ issued+2≤reversal := by
  unfold report earlier at *
  grind

theorem necessaryRoom (issued : Nat) (reversal : Nat) : (∃ n : Nat, report «rav-dimi» issued n reversal) ↔ issued+2≤reversal := by
  unfold report
  constructor
  · grind
  · intro h; exact ⟨issued+1, by grind⟩

end Talmud.ReversingPractice
