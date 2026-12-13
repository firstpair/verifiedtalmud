import VerifiedTalmud.Catalog

namespace Talmud.QuantityQualification
open Catalog

/- SOURCE: Eruvin 64b:4.
MODELING: Rav Nahman's report limits the earlier assertion to the named measure. Compare textual domains only, not physiological effects or advice. -/

def actions (walk : Prop) (sleep : Prop) := walk ∨ sleep

def limited (p : Person) (amount : Nat) (quarter : Nat) (walk : Prop) (sleep : Prop) := p=«rav-nachman-b-yaakov» ∧ amount=quarter ∧ (walk ∨ sleep)

theorem excessCase (amount : Nat) (quarter : Nat) (walk : Prop) (sleep : Prop) : quarter<amount → actions walk sleep → ¬limited «rav-nachman-b-yaakov» amount quarter walk sleep ∧ (walk ∨ sleep) := by
  unfold actions limited at *
  grind

theorem restrictedRange (amount : Nat) (quarter : Nat) (walk : Prop) (sleep : Prop) : quarter≤amount → (¬(actions walk sleep ↔ limited «rav-nachman-b-yaakov» amount quarter walk sleep) ↔ quarter<amount ∧ (walk ∨ sleep)) := by
  unfold actions limited at *
  grind

end Talmud.QuantityQualification
