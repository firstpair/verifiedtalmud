import VerifiedTalmud.Catalog

namespace Talmud.WickSteward
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 5:1:16.
MODELING: Model Yose’s argument for taking responsibility by analogy with an honored wick official. Higher means the audience accepts the comparison in importance, not an actual rank. -/

def appeal (wicks : Prop) (appointed : Prop) (higher : Prop) (recognized : Prop) := wicks ∧ appointed ∧ higher → recognized

def force (wicks : Prop) (higher : Prop) := wicks ∧ higher

theorem appointmentConsequence (wicks : Prop) (appointed : Prop) (higher : Prop) (recognized : Prop) : force wicks higher → ¬recognized → (appeal wicks appointed higher recognized ↔ ¬appointed) := by
  unfold appeal force at *
  grind

theorem noConverse (wicks : Prop) (higher : Prop) (recognized : Prop) : recognized → appeal wicks True higher recognized ∧ appeal wicks False higher recognized := by
  unfold appeal at *
  grind

end Talmud.WickSteward
