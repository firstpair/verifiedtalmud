import VerifiedTalmud.Catalog

namespace Talmud.OrchardClearance
open Catalog

/- SOURCE: Bava Batra 83a:1–2.
MODELING: Following Yosef’s comparison with vineyard labor, apply the inferred four-cubit ox clearance on each external side where a distinct labor strip is required. Treat each side’s width independently. -/

def clear (p : Person) (left right : Nat) :=
  p=«rav-yehudah-b-yechezkel» ∧ 4≤left ∧ 4≤right

theorem divide (n : Nat) : (∃ a b, a+b=n ∧ clear «rav-yehudah-b-yechezkel» a b) ↔ 8≤n := by
  unfold clear
  constructor
  · rintro ⟨a,b,h⟩; grind
  · intro h; exact ⟨4,n-4,by grind⟩

theorem forced (a b : Nat) (h : a+b=8) : clear «rav-yehudah-b-yechezkel» a b ↔ a=b := by
  unfold clear at *
  grind

end Talmud.OrchardClearance
