import VerifiedTalmud.Catalog

namespace Talmud.LinenPromise
open Catalog

/- SOURCE: Bava Metzia 49a:4.
MODELING: Quantities in original contractual linen units. Rav requires the paid portion, leaving only an oral commitment on the rest. Do not infer a pricing convention. -/

def settled (p : Person) (promised : Nat) (paid : Nat) (delivered : Nat) (verbal : Nat) := p=rav ∧ delivered=paid ∧ promised=delivered+verbal

theorem unpaidResidue (promised : Nat) (paid : Nat) (delivered : Nat) (verbal : Nat) : settled rav promised paid delivered verbal → (0<verbal ↔ paid<promised) := by
  unfold settled at *
  grind

theorem extraPrepayment (promised : Nat) (paid : Nat) (delivered : Nat) (verbal : Nat) : settled rav promised paid delivered verbal → (∀ n : Nat, n≤verbal → settled rav promised (paid+n) (delivered+n) (verbal-n)) := by
  unfold settled at *
  grind

end Talmud.LinenPromise
