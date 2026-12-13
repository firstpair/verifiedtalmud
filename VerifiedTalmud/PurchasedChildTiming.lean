import VerifiedTalmud.Catalog

namespace Talmud.PurchasedChildTiming
open Catalog

/- SOURCE: Shabbat 135b:3–4.
MODELING: Compare the two purchase sequences named in the baraita, with one and eight as the reported timing categories. Exclude simultaneous events. -/

def cases (acquired : Nat) (birth : Nat) (day : Nat) := (acquired<birth ∧ day=8) ∨ (birth<acquired ∧ day=1)

theorem orderDeterminesCategory (acquired : Nat) (birth : Nat) (day : Nat) : cases acquired birth day → (1<day ↔ acquired<birth) := by
  unfold cases at *
  grind

theorem recoveringTheChronology (acquired : Nat) (birth : Nat) (day : Nat) : cases acquired birth day → day≠8 → day=1 ∧ birth<acquired := by
  unfold cases at *
  grind

end Talmud.PurchasedChildTiming
