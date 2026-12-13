import VerifiedTalmud.Catalog

namespace Talmud.GrainRate
open Catalog

/- SOURCE: Gittin 57a:17.
MODELING: Quantities per dinar in the anonymous market account. Count original modiot, without identifying their volume or ascribing causation. -/

def rates (dinars : Nat) (original : Nat) (reduced : Nat) := original=40*dinars ∧ reduced+dinars=original

theorem loss (dinars : Nat) (original : Nat) (reduced : Nat) : rates dinars original reduced → original-reduced=dinars ∧ 40*(original-reduced)=original := by
  unfold rates at *
  grind

theorem rateRecovery (dinars : Nat) (original : Nat) (reduced : Nat) : rates dinars original reduced → (reduced+39=original ↔ dinars=39) := by
  unfold rates at *
  grind

end Talmud.GrainRate
