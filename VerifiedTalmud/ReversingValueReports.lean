import VerifiedTalmud.Catalog

namespace Talmud.ReversingValueReports
open Catalog

/- SOURCE: Bava Metzia 57a:4–6.
MODELING: Use Torah versus rabbinic basis for the duty to make up value. Test only the proposed reversal at the nullification level in this answer. Challenge denotes requiring a Torah basis on Rabbi Yohanan's side. -/

def firstView (p : Person) (johananTorah : Prop) (lakishTorah : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬johananTorah ∧ lakishTorah

def revised (p : Person) (johananTorah : Prop) (lakishTorah : Prop) := p=«rabbi-shimon-b-lakish» ∧ johananTorah ∧ ¬lakishTorah

def constraint (johananTorah : Prop) (challenge : Prop) := challenge → johananTorah

theorem reversalTurnsDecisive (johananTorah : Prop) (lakishTorah : Prop) (challenge : Prop) : challenge → ((firstView «rabbi-yochanan-b-napacha» johananTorah lakishTorah ∨ revised «rabbi-shimon-b-lakish» johananTorah lakishTorah) ∧ constraint johananTorah challenge ↔ revised «rabbi-shimon-b-lakish» johananTorah lakishTorah) := by
  unfold firstView revised constraint at *
  grind

theorem invariantDisagreement (johananTorah : Prop) (lakishTorah : Prop) : (firstView «rabbi-yochanan-b-napacha» johananTorah lakishTorah ∨ revised «rabbi-shimon-b-lakish» johananTorah lakishTorah) → ¬(johananTorah ↔ lakishTorah) ∧ (lakishTorah ↔ firstView «rabbi-yochanan-b-napacha» johananTorah lakishTorah) := by
  unfold firstView revised at *
  grind

end Talmud.ReversingValueReports
