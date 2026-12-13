import VerifiedTalmud.Catalog

namespace Talmud.MaternalReference
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:12:12.
MODELING: For the two maternal cases compared by Simeon ben Yohai, record the verse's designation and the explicit alternative in the second case. Do not impose a negative designation on the first case beyond the wording. -/

def reading (p : Person) (israelite : Prop) (yourSon : Prop) (herSon : Prop) := p=«shimon-bar-yochai» ∧ (yourSon ↔ israelite) ∧ (¬israelite → herSon)

theorem noGap (israelite : Prop) (yourSon : Prop) (herSon : Prop) : reading «shimon-bar-yochai» israelite yourSon herSon → (yourSon ∨ herSon) ∧ (¬yourSon → herSon ∧ ¬israelite) := by
  unfold reading at *
  grind

theorem asymmetry (israelite : Prop) (yourSon : Prop) : israelite → yourSon → reading «shimon-bar-yochai» israelite yourSon True ∧ reading «shimon-bar-yochai» israelite yourSon False := by
  unfold reading at *
  grind

end Talmud.MaternalReference
