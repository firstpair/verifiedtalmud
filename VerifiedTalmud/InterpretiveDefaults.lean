import VerifiedTalmud.Catalog

namespace Talmud.InterpretiveDefaults
open Catalog

/- SOURCE: Sanhedrin 52b:23–24.
MODELING: Compare the logical force of a leniency argument with Yonatan's textual default. Least denotes the premise about ranking. No application or procedure is modeled. -/

def rankBased (unspecified : Prop) (least : Prop) := unspecified ∧ least

def defaultRule (p : Person) (unspecified : Prop) := p=«rabbi-yonatan» ∧ unspecified

theorem separateRationales (unspecified : Prop) (least : Prop) : ¬(rankBased unspecified least ↔ defaultRule «rabbi-yonatan» unspecified) ↔ unspecified ∧ ¬least := by
  unfold rankBased defaultRule at *
  grind

theorem rankDependence (unspecified : Prop) (least : Prop) : unspecified → ¬(rankBased unspecified least ↔ rankBased unspecified (¬least)) ∧ defaultRule «rabbi-yonatan» unspecified := by
  unfold rankBased defaultRule at *
  grind

end Talmud.InterpretiveDefaults
