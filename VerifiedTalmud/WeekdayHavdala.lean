import VerifiedTalmud.Catalog

namespace Talmud.WeekdayHavdala
open Catalog

/- SOURCE: Chullin 26b:18.
MODELING: Test Zeira’s series explanation of a midweek reference to day seven against an occasion-only rule. -/

def account (p : Person) (series : Prop) (mentionsSeven : Prop) := p=«rav-zera» ∧ (series → mentionsSeven)

def occasion (weekday : Prop) (mentionsSeven : Prop) := mentionsSeven → ¬weekday

theorem conflict (weekday : Prop) (series : Prop) (mentionsSeven : Prop) : account «rav-zera» series mentionsSeven → series → weekday → ¬occasion weekday mentionsSeven := by
  unfold account occasion at *
  grind

theorem omittedReference (weekday : Prop) (series : Prop) (mentionsSeven : Prop) : account «rav-zera» series mentionsSeven → occasion weekday mentionsSeven → weekday → ¬series ∧ ¬mentionsSeven := by
  unfold account occasion at *
  grind

end Talmud.WeekdayHavdala
