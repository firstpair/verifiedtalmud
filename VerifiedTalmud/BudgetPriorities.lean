import VerifiedTalmud.Catalog

namespace Talmud.BudgetPriorities
open Catalog

/- SOURCE: Shabbat 129a:13–14.
MODELING: Model only the ordering of goods by the two substitutions in Rav's report in the specified shortfall case. Higher numbers mean greater priority. No market-price or health claim. -/

def priorities (p : Person) (beams : Nat) (shoes : Nat) (meal : Nat) := p=rav ∧ beams<shoes ∧ shoes<meal

theorem compositePrecedence (beams : Nat) (shoes : Nat) (meal : Nat) : priorities rav beams shoes meal → beams+2≤meal := by
  unfold priorities at *
  grind

theorem shortScale (beams : Nat) (shoes : Nat) (meal : Nat) : meal=beams+2 → (priorities rav beams shoes meal ↔ shoes=beams+1) := by
  unfold priorities at *
  grind

end Talmud.BudgetPriorities
