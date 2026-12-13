import VerifiedTalmud.Catalog

namespace Talmud.MarketDurationReadings
open Catalog

/- SOURCE: Shabbat 21b:3–4.
MODELING: Use Rabbi Yohanan's market endpoint and count from sunset. Compare the first-light window with a fuel quantity spanning the full interval. Exclude the endpoint from the window. Neither criterion is a relighting rule. -/

def opportunity (p : Person) (nowTick : Nat) (marketEnd : Nat) (lit : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬lit ∧ nowTick<marketEnd

def supply (p : Person) (marketEnd : Nat) (fuel : Nat) := p=«rabbi-yochanan-b-napacha» ∧ marketEnd≤fuel

theorem insufficientFuel (nowTick : Nat) (marketEnd : Nat) (lit : Prop) : opportunity «rabbi-yochanan-b-napacha» nowTick marketEnd lit → (¬supply «rabbi-yochanan-b-napacha» marketEnd (marketEnd-nowTick) ↔ 0<nowTick) := by
  unfold opportunity supply at *
  grind

theorem noRelightingImplication (nowTick : Nat) (marketEnd : Nat) (fuel : Nat) (lit : Prop) : supply «rabbi-yochanan-b-napacha» marketEnd fuel → nowTick<marketEnd → (opportunity «rabbi-yochanan-b-napacha» nowTick marketEnd lit ↔ ¬lit) ∧ nowTick<fuel := by
  unfold opportunity supply at *
  grind

end Talmud.MarketDurationReadings
