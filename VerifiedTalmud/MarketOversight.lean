import VerifiedTalmud.Catalog

namespace Talmud.MarketOversight
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 5:5:2.
MODELING: Compare Rav's reported practice with the two descriptions of the overseer's mandate. Check coverage only without adjudicating the exchange. -/

def practice (p : Person) (measures : Prop) (prices : Prop) := p=rav ∧ measures ∧ ¬prices

def wide (measures : Prop) (prices : Prop) := measures ∧ prices

theorem coverageGap (measures : Prop) (prices : Prop) : practice rav measures prices → measures ∧ ¬wide measures prices := by
  unfold practice wide at *
  grind

theorem exactRepair (measures : Prop) (prices : Prop) : practice rav measures prices → ∀ b : Prop, wide measures b ↔ b := by
  unfold practice wide at *
  grind

end Talmud.MarketOversight
