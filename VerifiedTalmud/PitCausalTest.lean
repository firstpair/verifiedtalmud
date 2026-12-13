import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 50b:5-8. Rav invokes the pit’s air and Shmuel includes impact. The Gemara distinguishes an elevation, while wool refutes an impact-only interpretation.
MODEL: Model two possible causes of compensable loss. Compare an impact-only hypothesis, without importing additional liability conditions.
-/
namespace Talmud.PitCausalTest
open Catalog

def liable (v : Person) (air impact : Prop) :=
  air ∨ (v=«shmuel-(amora)» ∧ impact)

theorem witness (a i : Prop) :
    ¬(liable «rav» a i ↔ liable «shmuel-(amora)» a i) ↔ i ∧ ¬a := by
  simp [liable,«rav»,«shmuel-(amora)»] <;> grind

theorem twoTests (a i : Prop) :
    (liable «rav» a i ↔ liable «shmuel-(amora)» a i) ∧ (liable «shmuel-(amora)» a i ↔ i) ↔ (a↔i) := by
  simp [liable,«rav»,«shmuel-(amora)»] <;> grind

end Talmud.PitCausalTest
