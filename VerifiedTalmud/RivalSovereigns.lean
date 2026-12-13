import VerifiedTalmud.Catalog

namespace Talmud.RivalSovereigns
open Catalog

/- SOURCE: Horayot 11b:2.
MODELING: Contrast the initial inference from a rival with Hiyya’s answer distinguishing actual subordination. Compare only these possible obstacles to sovereign standing. -/

def initial (rival : Prop) := rival

def reply (p : Person) (subjectToOther : Prop) := p=«rabbi-chiyya» ∧ subjectToOther

theorem independentKings (rival : Prop) (subjectToOther : Prop) : initial rival ∧ ¬reply «rabbi-chiyya» subjectToOther ↔ rival ∧ ¬subjectToOther := by
  unfold initial reply at *
  grind

theorem convergenceCondition (rival : Prop) (subjectToOther : Prop) : rival → ((initial rival ↔ reply «rabbi-chiyya» subjectToOther) ↔ subjectToOther) := by
  unfold initial reply at *
  grind

end Talmud.RivalSovereigns
