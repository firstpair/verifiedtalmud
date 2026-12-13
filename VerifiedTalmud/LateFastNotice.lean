import VerifiedTalmud.Catalog

namespace Talmud.LateFastNotice
open Catalog

/- SOURCE: Taanit 24a:11.
MODELING: Compare the concern over absent acceptance the previous evening with Rabbi Yohanan's answer invoking attachment to the patriarchal household. Use only these two grounds. -/

def personal (p : Person) (accepted : Prop) (bound : Prop) := p=«rabbi-shimon-b-lakish» ∧ (bound → accepted)

def collective (p : Person) (accepted : Prop) (attached : Prop) (bound : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (bound ↔ accepted ∨ attached)

theorem lateNotice (accepted : Prop) (attached : Prop) (bound : Prop) : collective «rabbi-yochanan-b-napacha» accepted attached bound → (¬personal «rabbi-shimon-b-lakish» accepted bound ↔ attached ∧ ¬accepted) := by
  unfold personal collective at *
  grind

theorem alternativeExplanation (accepted : Prop) (attached : Prop) (bound : Prop) : ¬accepted → ¬bound → (personal «rabbi-shimon-b-lakish» accepted bound ∧ collective «rabbi-yochanan-b-napacha» accepted attached bound ↔ ¬attached) := by
  unfold personal collective at *
  grind

end Talmud.LateFastNotice
