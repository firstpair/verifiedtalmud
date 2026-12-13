import VerifiedTalmud.Catalog

namespace Talmud.RespectWithoutSanctity
open Catalog

/- SOURCE: Shabbat 22a:3.
MODELING: Read Shmuel's objection as testing a necessity claim. Yosef's response supplies an independent respect-based ground. Test only this implication. -/

def question (p : Person) (sanctity : Prop) (barred : Prop) := p=«shmuel-(amora)» ∧ (barred → sanctity)

def reply (p : Person) (disrespect : Prop) (barred : Prop) := p=«rav-yosef-b-chiyya» ∧ (disrespect → barred)

theorem chainCreatesTension (sanctity : Prop) (disrespect : Prop) (barred : Prop) : question «shmuel-(amora)» sanctity barred → reply «rav-yosef-b-chiyya» disrespect barred → disrespect → sanctity := by
  unfold question reply at *
  grind

theorem distinguishingExample (sanctity : Prop) (disrespect : Prop) (barred : Prop) : disrespect → ¬sanctity → (question «shmuel-(amora)» sanctity barred ↔ ¬reply «rav-yosef-b-chiyya» disrespect barred) := by
  unfold question reply at *
  grind

end Talmud.RespectWithoutSanctity
