import VerifiedTalmud.Catalog

namespace Talmud.LevirCondition
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:5:5.
MODELING: Model the closing general condition as necessary only. Compare Eleazar’s permission and Joshua ben Levi’s prohibition in the stated waiting case. -/

def rule (barred : Prop) (stipulated : Prop) := stipulated → barred

def permission (p : Person) (barred : Prop) := p=«rabbi-elazar-b-pedat» ∧ ¬barred

def prohibition (p : Person) (barred : Prop) := p=«rabbi-yehoshua-b-levi» ∧ barred

theorem excludedStipulation (barred : Prop) (stipulated : Prop) : permission «rabbi-elazar-b-pedat» barred → rule barred stipulated → ¬stipulated := by
  unfold rule permission at *
  grind

theorem openConverse (barred : Prop) : prohibition «rabbi-yehoshua-b-levi» barred → rule barred True ∧ rule barred False := by
  unfold rule prohibition at *
  grind

end Talmud.LevirCondition
