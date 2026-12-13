import VerifiedTalmud.Catalog

namespace Talmud.DeclarationOpening
open Catalog

/- SOURCE: Sotah 48a:1–2.
MODELING: Reish Lakish imposes a necessary opening clause on the declarations of other tithes. The two subsequent declarations stand for any two covered by this rule. -/

def admissible (p : Person) (first : Prop) (second : Prop) (poor : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((second → first) ∧ (poor → first))

theorem criterion (first : Prop) (second : Prop) (poor : Prop) (h : ¬first) : admissible «rabbi-shimon-b-lakish» first second poor ↔ ¬second ∧ ¬poor := by
  unfold admissible at *
  grind

theorem consequence (first : Prop) (second : Prop) (poor : Prop) : admissible «rabbi-shimon-b-lakish» first second poor ↔ admissible «rabbi-shimon-b-lakish» first second False ∧ admissible «rabbi-shimon-b-lakish» first False poor := by
  unfold admissible at *
  grind

end Talmud.DeclarationOpening
