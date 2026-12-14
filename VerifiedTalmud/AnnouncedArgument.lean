import VerifiedTalmud.Catalog

namespace Talmud.AnnouncedArgument
open Catalog

/- SOURCE: Sanhedrin 43a:12–13.
MODELING: Yosei bar Hanina’s affirmative rule is tested for a student who at least announced an argument. The case of a mere announcement stays unresolved. -/

def rule (p : Person) (explained : Prop) (counted : Prop) := p=«rabbi-yose-b-chanina» ∧ (explained → counted)

def strong (explained : Prop) (counted : Prop) := explained ↔ counted

theorem overreach (explained : Prop) (counted : Prop) : rule «rabbi-yose-b-chanina» explained counted ∧ ¬strong explained counted ↔ counted ∧ ¬explained := by
  unfold rule strong at *
  grind

theorem openCase  : rule «rabbi-yose-b-chanina» False True ∧ rule «rabbi-yose-b-chanina» False False ∧ ¬rule «rabbi-yose-b-chanina» True False := by
  unfold rule at *
  grind

end Talmud.AnnouncedArgument
