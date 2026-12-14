import VerifiedTalmud.Catalog

namespace Talmud.DoublePaymentTiming
open Catalog

/- SOURCE: Bava Kamma 67b:17.
MODELING: Model Rav’s two branches for a second thief. FirstLoss is the time of the owner’s despair. Events are strictly ordered. Due counts total liability including principal, disregarding other remedies. -/

def schedule (p : Person) (firstLoss : Nat) (secondTaking : Nat) (principal : Nat) (due : Nat) := p=rav ∧ (secondTaking<firstLoss → due=principal) ∧ (firstLoss<secondTaking → due=2*principal)

theorem recoveryOfOrder (firstLoss : Nat) (secondTaking : Nat) (principal : Nat) (due : Nat) : schedule rav firstLoss secondTaking principal due → firstLoss≠secondTaking → 0<principal → (principal<due ↔ firstLoss<secondTaking) := by
  unfold schedule at *
  grind

theorem maximumChange (firstLoss : Nat) (secondTaking : Nat) (principal : Nat) (due : Nat) : schedule rav firstLoss secondTaking principal due → secondTaking<firstLoss → ∀ t d : Nat, firstLoss<t → schedule rav firstLoss t principal d → d=due+principal := by
  unfold schedule at *
  grind

end Talmud.DoublePaymentTiming
