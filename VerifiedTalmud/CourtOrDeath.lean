import VerifiedTalmud.Catalog

namespace Talmud.CourtOrDeath
open Catalog

/- SOURCE: Shevuot 48a:8–11.
MODELING: Index the oath trigger in the case of the borrower dying first. Compare Ami's proposed trial threshold with Nahman's objection. The latter concerns the trigger, not his final practical ruling. -/

def ami (p : Person) (trial : Nat) (lender : Nat) := p=«rabbi-ammi» ∧ trial<lender

def objection (p : Person) (death : Nat) (lender : Nat) := p=«rav-nachman-b-yaakov» ∧ death<lender

theorem disagreementWindow (death : Nat) (trial : Nat) (lender : Nat) : death≤trial → (¬(ami «rabbi-ammi» trial lender ↔ objection «rav-nachman-b-yaakov» death lender) ↔ death<lender ∧ lender≤trial) := by
  unfold ami objection at *
  grind

theorem delayThreshold (delay : Nat) (trial lender : Nat) : ami «rabbi-ammi» trial lender → (¬ami «rabbi-ammi» (trial+delay) lender ↔ lender-trial≤delay) := by
  unfold ami at *
  grind

end Talmud.CourtOrDeath
