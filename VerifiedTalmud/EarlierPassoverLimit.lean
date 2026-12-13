import VerifiedTalmud.Catalog

namespace Talmud.EarlierPassoverLimit
open Catalog

/- SOURCE: Pesachim 99b:1–4.
MODELING: Compare Huna's application to Yose and Pappa's to Yehuda. Record only the additional restricted interval on Passover eve before darkness. Assume the near-minha point precedes minha. -/

def huna (p : Person) (closeTime : Nat) (dark : Nat) (tick : Nat) := p=«rav-huna» ∧ closeTime≤tick ∧ tick<dark

def pappa (p : Person) (closeTime : Nat) (minha : Nat) (tick : Nat) := p=«rav-pappa» ∧ closeTime≤tick ∧ tick<minha

theorem differenceOfExtensions (closeTime : Nat) (minha : Nat) (dark : Nat) (tick : Nat) : closeTime<minha → minha<dark → (huna «rav-huna» closeTime dark tick ∧ ¬pappa «rav-pappa» closeTime minha tick ↔ minha≤tick ∧ tick<dark) := by
  unfold huna pappa at *
  grind

theorem sharedBeginning (closeTime : Nat) (minha : Nat) (dark : Nat) (tick : Nat) : closeTime<minha → minha<dark → tick<minha → (huna «rav-huna» closeTime dark tick ↔ pappa «rav-pappa» closeTime minha tick) ∧ huna «rav-huna» closeTime dark closeTime ∧ pappa «rav-pappa» closeTime minha closeTime := by
  unfold huna pappa at *
  grind

end Talmud.EarlierPassoverLimit
