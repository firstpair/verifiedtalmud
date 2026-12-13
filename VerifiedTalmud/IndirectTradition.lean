import VerifiedTalmud.Catalog

namespace Talmud.IndirectTradition
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 2:5:6.
MODELING: Test direct acquaintance as a necessary condition for citing both traditions in Zeira’s questions to Assi. The channels are Assi’s answers to these questions. Knew means acquaintance with both original speakers, not either one. -/

def channels (p : Person) (viaJohn : Prop) (viaAda : Prop) (barReport : Prop) (ravReport : Prop) := p=«rav-zera» ∧ (viaJohn → barReport) ∧ (viaAda → ravReport)

def strictTest (knew : Prop) (barReport : Prop) (ravReport : Prop) := barReport ∧ ravReport → knew

theorem indirectSupport (knew : Prop) (viaJohn : Prop) (viaAda : Prop) (barReport : Prop) (ravReport : Prop) : channels «rav-zera» viaJohn viaAda barReport ravReport → viaJohn → viaAda → (strictTest knew barReport ravReport ↔ knew) := by
  unfold channels strictTest at *
  grind

theorem countermodel  : channels «rav-zera» True True True True ∧ ¬strictTest False True True := by
  unfold channels strictTest at *
  grind

end Talmud.IndirectTradition
