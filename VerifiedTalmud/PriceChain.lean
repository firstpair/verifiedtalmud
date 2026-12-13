import VerifiedTalmud.Catalog

namespace Talmud.PriceChain
open Catalog

/- SOURCE: Bava Metzia 63a:2–3.
MODELING: Oshaya’s successive conversions at current market prices. Test the chain through wine and oil, keeping earlier exchanges fixed. -/

def chain (p : Person) (wheat wine oil : Prop) := p=«rabbi-oshaya» ∧ wheat ∧ wine ∧ oil

theorem last (w v : Prop) : chain «rabbi-oshaya» w v True ∧ ¬chain «rabbi-oshaya» w v False ↔ w ∧ v := by
  unfold chain at *
  grind

theorem first (w v : Prop) : (∀ o, ¬chain «rabbi-oshaya» w v o) ↔ ¬w ∨ ¬v := by
  constructor
  · intro h; specialize h True; unfold chain at h; grind
  · unfold chain; grind

end Talmud.PriceChain
