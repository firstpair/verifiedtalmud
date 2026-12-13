import VerifiedTalmud.Catalog

namespace Talmud.MitreCorrelation
open Catalog

/- SOURCE: Gittin 7a:14–15.
MODELING: Hisda’s reading with two persons applying the same garland permission. Model permission, not actual dress. -/

def paired (p : Person) (mitre : Prop) (first : Prop) (second : Prop) := p=«rav-chisda» ∧ (first ↔ mitre) ∧ (second ↔ mitre)

theorem noIndividualSplit (mitre : Prop) (first : Prop) (second : Prop) : paired «rav-chisda» mitre first second → (first ↔ second) := by
  unfold paired at *
  grind

theorem collectiveRemoval (mitre : Prop) (first : Prop) (second : Prop) : paired «rav-chisda» mitre first second → (¬mitre ↔ ¬first ∨ ¬second) := by
  unfold paired at *
  grind

end Talmud.MitreCorrelation
