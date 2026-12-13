import VerifiedTalmud.Catalog

namespace Talmud.IndependentProfits
open Catalog

/- SOURCE: Bava Metzia 65b:4.
MODELING: Safra’s four possibilities for profit permission. Compare the two mixed cases to blanket joint or exclusive assignments. -/

def mixed (p : Person) (seller : Prop) (buyer : Prop) := p=«rav-safra» ∧ ((seller ∧ ¬buyer) ∨ (buyer ∧ ¬seller))

def shared (seller : Prop) (buyer : Prop) := (seller ∧ buyer) ∨ (¬seller ∧ ¬buyer)

theorem exactPartition (seller : Prop) (buyer : Prop) : mixed «rav-safra» seller buyer ↔ ¬shared seller buyer := by
  unfold mixed shared at *
  grind

theorem noComplementaryRule (seller : Prop) (buyer : Prop) : (mixed «rav-safra» seller buyer ↔ mixed «rav-safra» (¬seller) (¬buyer)) ∧ (mixed «rav-safra» seller buyer ↔ shared seller (¬buyer)) := by
  unfold mixed shared at *
  grind

end Talmud.IndependentProfits
