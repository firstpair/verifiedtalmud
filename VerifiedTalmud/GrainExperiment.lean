import VerifiedTalmud.Catalog

namespace Talmud.GrainExperiment
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:4:3–4.
MODELING: Yohanan ben Nuri and the Rabbis dispute the result rather than whether checking took place. Use the capacity standard as the shared bridge. -/

def positive (p : Person) (tested : Prop) (capable : Prop) := p=«rabbi-yohanan-b-nuri» ∧ tested ∧ capable

def negative (tested : Prop) (capable : Prop) := tested ∧ ¬capable

def testRule (capable : Prop) (liable : Prop) := liable ↔ capable

theorem sharedProcedure (tested : Prop) (capable : Prop) : positive «rabbi-yohanan-b-nuri» tested capable ∨ negative tested capable ↔ tested := by
  unfold positive negative at *
  grind

theorem liabilityIdentifiesReading (tested : Prop) (capable : Prop) (liable : Prop) : testRule capable liable → tested → (positive «rabbi-yohanan-b-nuri» tested capable ↔ liable) ∧ (negative tested capable ↔ ¬liable) := by
  unfold positive negative testRule at *
  grind

end Talmud.GrainExperiment
