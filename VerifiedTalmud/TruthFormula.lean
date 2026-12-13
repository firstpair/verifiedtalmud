import VerifiedTalmud.Catalog

namespace Talmud.TruthFormula
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:3:8.
MODELING: Use Eleazar’s general interpretation of the truth formula as a sufficient indicator. Teacher denotes the specific marked ruling. -/

def rule (p : Person) (marked : Prop) (tradition : Prop) := p=«rabbi-elazar-b-pedat» ∧ (marked → tradition)

def exampleCase (marked : Prop) (teacher : Prop) := teacher → marked

theorem particularInference (marked : Prop) (tradition : Prop) (teacher : Prop) : rule «rabbi-elazar-b-pedat» marked tradition → exampleCase marked teacher → teacher → tradition := by
  unfold rule exampleCase at *
  grind

theorem converseGap (marked : Prop) : ¬marked → rule «rabbi-elazar-b-pedat» marked True ∧ rule «rabbi-elazar-b-pedat» marked False := by
  unfold rule at *
  grind

end Talmud.TruthFormula
