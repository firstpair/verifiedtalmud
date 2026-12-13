import VerifiedTalmud.Catalog
/-! 6a:6–9. EXPLANATION Both positions need authentication. The role of the academies differs. -/
namespace Talmud.BabylonianAttestation
open Catalog

def available (p : Person) (academy : Prop) := p = «rav» ∧ academy
def declare (p : Person) (academy : Prop) := ¬ available p academy

theorem disagreement (a : Prop) : (declare «shmuel-(amora)» a ∧ ¬declare «rav» a) ↔ a := by
  classical
  simp [declare,available,show «shmuel-(amora)» ≠ «rav» by decide]

theorem commonNeed (a : Prop) : (declare «shmuel-(amora)» a ∧ declare «rav» a) ↔ ¬a := by
  simp [declare,available,show «shmuel-(amora)» ≠ «rav» by decide]

end Talmud.BabylonianAttestation
