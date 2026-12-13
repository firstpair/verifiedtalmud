import VerifiedTalmud.Catalog

namespace Talmud.PebbleQuarterQuestion
open Catalog

/- SOURCE: Bava Kamma 19a:3.
MODELING: Model Rav Ashi's alternatives for atypical cases using exact integer multiples. Keep the question open. -/

def rate (p : Person) (loss : Nat) (payment : Nat) (reduced : Prop) := p=«rav-ashi» ∧ ((reduced ∧ loss=4*payment) ∨ (¬reduced ∧ loss=2*payment))

theorem diagnostic (loss : Nat) (payment : Nat) (reduced : Prop) : rate «rav-ashi» loss payment reduced → 0<loss → (2*payment<loss ↔ reduced) := by
  unfold rate at *
  grind

theorem comparison (loss : Nat) (payment : Nat) : rate «rav-ashi» loss payment True → ∀ n : Nat, rate «rav-ashi» loss n False → n=2*payment ∧ (payment=n ↔ loss=0) := by
  unfold rate at *
  grind

end Talmud.PebbleQuarterQuestion
