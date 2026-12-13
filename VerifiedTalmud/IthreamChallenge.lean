import VerifiedTalmud.Catalog

namespace Talmud.IthreamChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 2:4:4.
MODELING: Reconstruct the question raised by Ithream's listing under Eglah. Treat identification with Michal as a hypothesis. Test a restricted, earlier interval as an alternative to absolute childlessness without deciding the closing gloss. -/

def listing (p : Person) (born : Prop) := p=«ithream» ∧ born

def identification (same : Prop) (childless : Prop) (born : Prop) := same ∧ born → ¬childless

def restricted (same : Prop) (childless : Prop) (born : Prop) (earlierBirth : Prop) := same ∧ born ∧ earlierBirth → ¬childless

theorem incompatibility (same : Prop) (childless : Prop) (born : Prop) : listing «ithream» born → identification same childless born → childless → ¬same := by
  unfold listing identification at *
  grind

theorem temporalAlternative (same : Prop) (childless : Prop) (born : Prop) (earlierBirth : Prop) : listing «ithream» born → same → childless → (restricted same childless born earlierBirth ∧ ¬identification same childless born ↔ ¬earlierBirth) := by
  unfold listing identification restricted at *
  grind

end Talmud.IthreamChallenge
