import VerifiedTalmud.Catalog

namespace Talmud.ParallelNazirPeriods
open Catalog

/- SOURCE: Nazir 59b:1–3.
MODELING: Represent Joshua's plan by elapsed days to the two purity offerings. StartDay is the new partner's delay before starting. The uncertain impurity offering is separate. -/

def arrangement (p : Person) (startDay : Nat) (survivor : Nat) (partner : Nat) (impure : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ partner=startDay+30 ∧ ((impure ∧ startDay=0 ∧ survivor=60) ∨ (¬impure ∧ startDay=30 ∧ survivor=30))

theorem conservedSchedule (startDay : Nat) (survivor : Nat) (partner : Nat) (impure : Prop) : arrangement «rabbi-yehoshua-b-hananyah» startDay survivor partner impure → survivor+partner=90 ∧ (survivor+30=partner ∨ partner+30=survivor) := by
  unfold arrangement at *
  grind

theorem whoseOfferingComesFirst (startDay : Nat) (survivor : Nat) (partner : Nat) (impure : Prop) : arrangement «rabbi-yehoshua-b-hananyah» startDay survivor partner impure → (impure ↔ partner<survivor) ∧ (¬impure ↔ partner=60) := by
  unfold arrangement at *
  grind

end Talmud.ParallelNazirPeriods
