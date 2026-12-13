import VerifiedTalmud.Catalog

namespace Talmud.AdornedShops
open Catalog

/- SOURCE: Avodah Zarah 12b:6.
MODELING: Count the two kinds of shops in the Beit Shean ruling. Both occur, and only the unadorned ones may be used. -/

def mixed (shops : Nat) (adorned : Nat) (allowed : Nat) := 0<adorned ∧ 0<allowed ∧ shops=adorned+allowed

theorem blanketRulesFail (shops : Nat) (adorned : Nat) (allowed : Nat) : mixed shops adorned allowed → 0<allowed ∧ allowed<shops := by
  unfold mixed at *
  grind

theorem cityMajority (shops : Nat) (adorned : Nat) (allowed : Nat) : mixed shops adorned allowed → (2*allowed>shops ↔ 2*adorned<shops) := by
  unfold mixed at *
  grind

end Talmud.AdornedShops
