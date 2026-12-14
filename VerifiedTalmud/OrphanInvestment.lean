import VerifiedTalmud.Catalog

namespace Talmud.OrphanInvestment
open Catalog

/- SOURCE: Bava Metzia 70a:5–6.
MODELING: Use the first report chain for the orphan exception without excluding the alternative. Booleans indicate nearness, with the ordinary class from the baraita. -/

def exceptional (p : Person) (profit : Prop) (loss : Prop) := p=«rav-chisda» ∧ profit ∧ ¬loss

def ordinary (profit : Prop) (loss : Prop) := profit ↔ loss

def pious (profit : Prop) (loss : Prop) := loss ∧ ¬profit

theorem outsideOrdinaryTerms (profit : Prop) (loss : Prop) : ¬ordinary profit loss ↔ exceptional «rav-chisda» profit loss ∨ pious profit loss := by
  unfold exceptional ordinary pious at *
  grind

theorem swappedExposures (profit : Prop) (loss : Prop) : exceptional «rav-chisda» profit loss → pious loss profit ∧ ¬exceptional «rav-chisda» loss profit := by
  unfold exceptional pious at *
  grind

end Talmud.OrphanInvestment
