import VerifiedTalmud.Catalog

namespace Talmud.DualBaraitaChallenge
open Catalog

/- SOURCE: Zevachim 115b:6–9.
MODELING: Use the two traditions heard from Hisda about continued firstborn service and preparation requirements. Compare the scope of the two objections. -/

def report (p : Person) (continued : Prop) (required : Prop) := p=«rav-chisda» ∧ ¬continued ∧ ¬required

def mishnah (continued : Prop) := continued

def baraita (continued : Prop) (required : Prop) := continued ∧ required

theorem differenceInCoverage (continued : Prop) (required : Prop) : mishnah continued → (baraita continued required ↔ required) := by
  unfold mishnah baraita at *
  grind

theorem independentObjections (continued : Prop) (required : Prop) : report «rav-chisda» continued required → ¬baraita (¬continued) required ∧ ¬baraita continued (¬required) := by
  unfold report baraita at *
  grind

end Talmud.DualBaraitaChallenge
