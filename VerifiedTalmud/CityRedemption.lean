import VerifiedTalmud.Catalog

namespace Talmud.CityRedemption
open Catalog
set_option autoImplicit false

/-! Walled houses in the inherited-property comparison.
Seller eligibility here includes the exclusions at 33b:10. -/
inductive Opinion where | named (p : Person) | sages

def perpetual (o : Opinion) (city seller : Prop) :=
  city ∧ (o = .sages ∨ (o = .named «rabi» ∧ seller))

def redeem (o : Opinion) (city seller withinYear : Prop) :=
  withinYear ∨ perpetual o city seller

theorem difference (c s w : Prop) :
    (redeem .sages c s w ∧ ¬ redeem (.named «rabi») c s w) ↔ c ∧ ¬s ∧ ¬w := by
  simp [redeem,perpetual]
  grind

theorem agreement (c s w : Prop) :
    (redeem .sages c s w ↔ redeem (.named «rabi») c s w) ↔ (c → s ∨ w) := by
  simp [redeem,perpetual]
  grind

theorem recovering_city (c s w : Prop) (h : ¬w) :
    (redeem .sages c s w ∧ redeem (.named «rabi») c s w) ↔ c ∧ s := by
  simp [redeem,perpetual,h]

theorem early_uninformative (c s : Prop) :
    redeem .sages c s True ∧ redeem (.named «rabi») (¬c) (¬s) True :=
  ⟨Or.inl trivial,Or.inl trivial⟩

end Talmud.CityRedemption
