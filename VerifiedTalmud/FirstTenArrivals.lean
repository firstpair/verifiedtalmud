import VerifiedTalmud.Catalog

namespace Talmud.FirstTenArrivals
open Catalog

/- SOURCE: Berakhot 47b:18.
MODELING: Rabbi Yehoshua ben Levi praises inclusion in the first ten. Assume one arrival at a time, with later arrivals counted separately. No quantification of reward. -/

def early (p : Person) (earlier : Nat) (later : Nat) (attendance : Nat) := p=«rabbi-yehoshua-b-levi» ∧ earlier<10 ∧ attendance=earlier+1+later

theorem recoveringMembership (earlier : Nat) (later : Nat) (attendance : Nat) : attendance=earlier+1+later → (early «rabbi-yehoshua-b-levi» earlier later attendance ↔ attendance≤later+10) := by
  unfold early at *
  grind

theorem hundredLaterArrivals (earlier : Nat) (later : Nat) (attendance : Nat) : early «rabbi-yehoshua-b-levi» earlier later attendance → later=100 → 101≤attendance ∧ attendance≤110 := by
  unfold early at *
  grind

end Talmud.FirstTenArrivals
