import VerifiedTalmud.Catalog

namespace Talmud.BarleyConsistency
open Catalog

/- SOURCE: Berakhot 38a:8–9.
MODELING: Use Hisda's identification of thick preparation with food and thin preparation with medicinal use. Shehakol and mezonot are the two alternatives here. -/

def purpose (p : Person) (thick : Prop) (food : Prop) := p=«rav-chisda» ∧ (thick ↔ food)

def thinRule (p : Person) (thick : Prop) (nourishment : Prop) := p=rav ∧ (¬thick → ¬nourishment)

def thickRule (p : Person) (thick : Prop) (nourishment : Prop) := p=«shmuel-(amora)» ∧ (thick → nourishment)

theorem jointRuling (thick : Prop) (food : Prop) (nourishment : Prop) : purpose «rav-chisda» thick food → thinRule rav thick nourishment → thickRule «shmuel-(amora)» thick nourishment → (nourishment ↔ food) := by
  unfold purpose thinRule thickRule at *
  grind

theorem mixedPurposeCounterexample  : thinRule rav False False ∧ thickRule «shmuel-(amora)» False False ∧ ¬purpose «rav-chisda» False True := by
  unfold purpose thinRule thickRule at *
  grind

end Talmud.BarleyConsistency
