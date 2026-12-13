import VerifiedTalmud.Catalog

namespace Talmud.DyeAppearance
open Catalog

/- SOURCE: Menachot 42b:13–14.
MODELING: Compare first use only with admission of a second appearance. Model express coverage for the first two uses without judging later ones. -/

def firstOnly (p : Person) (prior : Nat) := p=«rabbi-hanina-b-gamliel» ∧ prior=0

def secondAlso (p : Person) (prior : Nat) := p=«yohanan-b-dahavai» ∧ prior≤1

theorem afterTesting (prior : Nat) : secondAlso «yohanan-b-dahavai» prior ∧ ¬firstOnly «rabbi-hanina-b-gamliel» prior ↔ prior=1 := by
  unfold firstOnly secondAlso at *
  grind

theorem singleuseShift (prior : Nat) : firstOnly «rabbi-hanina-b-gamliel» prior → secondAlso «yohanan-b-dahavai» (prior+1) ∧ ¬firstOnly «rabbi-hanina-b-gamliel» (prior+1) := by
  unfold firstOnly secondAlso at *
  grind

end Talmud.DyeAppearance
