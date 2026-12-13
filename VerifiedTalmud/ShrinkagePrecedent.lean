import VerifiedTalmud.Catalog

namespace Talmud.ShrinkagePrecedent
open Catalog

/- SOURCE: Shabbat 37b:5–7.
MODELING: Restrict to a fully cooked dish with no exceptional personal need. Compare Rabbi Yohanan's allowance with the objection from Shmuel. The ambiguous dish does not establish which kind of shrinkage occurred. -/

def broad (p : Person) (accepted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ accepted

def restricted (p : Person) (improved : Prop) (accepted : Prop) := p=«shmuel-(amora)» ∧ (accepted ↔ ¬improved)

theorem informativePrecedent (improved : Prop) (accepted : Prop) : broad «rabbi-yochanan-b-napacha» accepted → (¬restricted «shmuel-(amora)» improved accepted ↔ improved) := by
  unfold broad restricted at *
  grind

theorem indeterminateDish (accepted : Prop) : broad «rabbi-yochanan-b-napacha» accepted → restricted «shmuel-(amora)» False accepted ∧ ¬restricted «shmuel-(amora)» True accepted := by
  unfold broad restricted at *
  grind

end Talmud.ShrinkagePrecedent
