import VerifiedTalmud.Catalog

namespace Talmud.TwoPairsOfTeachers
open Catalog

/- SOURCE: Zevachim 46b:4.
MODELING: True denotes holding one of the unnamed positions. Preserve the two reported pairs without reconstructing unreported alignments. -/

def pairs (a b c d : Person) (j l e y : Prop) := a=«rabbi-yochanan-b-napacha» ∧ b=«rabbi-shimon-b-lakish» ∧ c=«rabbi-elazar-b-pedat» ∧ d=«rabbi-yose-b-chanina» ∧ ¬(j ↔ l) ∧ ¬(e ↔ y)

theorem complementaryAlignment (john : Prop) (lake : Prop) (eleazar : Prop) (yose : Prop) : pairs «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» «rabbi-elazar-b-pedat» «rabbi-yose-b-chanina» john lake eleazar yose → ((john ↔ eleazar) ↔ (lake ↔ yose)) := by
  unfold pairs at *
  grind

theorem underdetermination  : pairs «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» «rabbi-elazar-b-pedat» «rabbi-yose-b-chanina» True False True False ∧ pairs «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» «rabbi-elazar-b-pedat» «rabbi-yose-b-chanina» True False False True := by
  unfold pairs at *
  grind

end Talmud.TwoPairsOfTeachers
