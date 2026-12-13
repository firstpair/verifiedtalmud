import VerifiedTalmud.Catalog

namespace Talmud.ThreePreparations
open Catalog

/- SOURCE: Beitzah 17b:5–6.
MODELING: Nahman bar Yitzhak cites Hananya’s version for the two houses. Compare meeting all three requirements simultaneously. -/

def strictRule (p : Person) (bread : Prop) (dish : Prop) (hot : Prop) := p=«rav-nahman-b-yitzhak» ∧ bread ∧ dish ∧ hot

def simple (dish : Prop) := dish

theorem extraPreparations (bread : Prop) (dish : Prop) (hot : Prop) : simple dish → (¬strictRule «rav-nahman-b-yitzhak» bread dish hot ↔ ¬bread ∨ ¬hot) := by
  unfold strictRule simple at *
  grind

theorem noCompensation (dish : Prop) : ¬dish → ¬strictRule «rav-nahman-b-yitzhak» True dish True ∧ ¬simple dish := by
  unfold strictRule simple at *
  grind

end Talmud.ThreePreparations
