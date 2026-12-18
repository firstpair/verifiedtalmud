import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MarketDurationReadings
open Catalog

/- SOURCE: Shabbat 21b:3–4.
MODELING: Use Rabbi Yohanan's market endpoint and count from sunset. Compare the first-light window with a fuel quantity spanning the full interval. Exclude the endpoint from the window. Neither criterion is a relighting rule. -/

def opportunity (p : Person) (nowTick : Nat) (marketEnd : Nat) (lit : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬lit ∧ nowTick<marketEnd

def supply (p : Person) (marketEnd : Nat) (fuel : Nat) := p=«rabbi-yochanan-b-napacha» ∧ marketEnd≤fuel

def attribution4 : List String := ["עד", "שתכלה", "רגל", "מן", "השוק", "ועד", "כמה", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "עד", "דכליא", "ריגלא", "דתרמודאי:"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution4.drop 8).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem insufficientFuel (nowTick : Nat) (marketEnd : Nat) (lit : Prop) : (participant «rabbah-bar-bar-chanah» = true) ∧
    (opportunity «rabbi-yochanan-b-napacha» nowTick marketEnd lit → (¬supply «rabbi-yochanan-b-napacha» marketEnd (marketEnd-nowTick) ↔ 0<nowTick)) := by
  refine ⟨by decide, ?_⟩
  unfold opportunity supply at *
  grind

theorem noRelightingImplication (nowTick : Nat) (marketEnd : Nat) (fuel : Nat) (lit : Prop) : (participant «rabbah-bar-bar-chanah» = true) ∧
    (supply «rabbi-yochanan-b-napacha» marketEnd fuel → nowTick<marketEnd → (opportunity «rabbi-yochanan-b-napacha» nowTick marketEnd lit ↔ ¬lit) ∧ nowTick<fuel) := by
  refine ⟨by decide, ?_⟩
  unfold opportunity supply at *
  grind

end Talmud.MarketDurationReadings
