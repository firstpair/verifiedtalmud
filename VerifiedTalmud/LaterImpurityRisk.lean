import VerifiedTalmud.Catalog

namespace Talmud.LaterImpurityRisk
open Catalog

/- SOURCE: Pesachim 78b:20–22.
MODELING: Model Rabbi Yohanan's communal reading and the concern about mistaken precedent. Early means impurity by application and late means impurity by the meal. Hold communal status fixed and consider only initially pure offerings. -/

def exception (p : Person) (publicCase : Prop) (early : Prop) := p=«rabbi-yochanan-b-napacha» ∧ publicCase ∧ early

def analogy (publicCase : Prop) (late : Prop) := publicCase ∧ late

theorem falsePrecedent (publicCase : Prop) (early : Prop) (late : Prop) : analogy publicCase late ∧ ¬exception «rabbi-yochanan-b-napacha» publicCase early ↔ publicCase ∧ late ∧ ¬early := by
  unfold exception analogy at *
  grind

theorem ifStatusPersists (publicCase : Prop) (early : Prop) (late : Prop) : (early → late) → (exception «rabbi-yochanan-b-napacha» publicCase early → analogy publicCase late) ∧ (¬(exception «rabbi-yochanan-b-napacha» publicCase early ↔ analogy publicCase late) ↔ publicCase ∧ late ∧ ¬early) := by
  unfold exception analogy at *
  grind

end Talmud.LaterImpurityRisk
