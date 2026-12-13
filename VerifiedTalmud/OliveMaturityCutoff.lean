import VerifiedTalmud.Catalog

namespace Talmud.OliveMaturityCutoff
open Catalog

/- SOURCE: Moed Katan 9b:20.
MODELING: Represent Yehuda's oil category with growth measured on a common integer scale and an exclusive one-third boundary. No uses of the oil are inferred. -/

def early (p : Person) (portion : Nat) (full : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 3*portion<full

theorem largestAdmissibleScale (portion : Nat) (full : Nat) : ∀ n, full=3*n → (early «rabbi-yehudah-b-ilai» portion full ↔ portion<n) := by
  unfold early at *
  grind

theorem lastStep (portion : Nat) (full : Nat) : early «rabbi-yehudah-b-ilai» portion full ∧ ¬early «rabbi-yehudah-b-ilai» (portion+1) full ↔ 3*portion<full ∧ full≤3*portion+3 := by
  unfold early at *
  grind

end Talmud.OliveMaturityCutoff
