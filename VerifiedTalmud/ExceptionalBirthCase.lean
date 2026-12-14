import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalBirthCase
open Catalog

/- SOURCE: Keritot 7b:11.
MODELING: Restrict to the enumerated cases, treating the final disputed delivery as a separate case from the common exemptions. -/

def baseline (duty : Prop) := ¬duty

def shimon (p : Person) (exceptional : Prop) (duty : Prop) := p=«shimon-bar-yochai» ∧ (duty ↔ exceptional)

theorem bifurcation (exceptional : Prop) (duty : Prop) : ¬(baseline duty ↔ shimon «shimon-bar-yochai» exceptional duty) ↔ exceptional := by
  unfold baseline shimon at *
  grind

theorem inferringAuthority (exceptional : Prop) (duty : Prop) : baseline duty ∨ shimon «shimon-bar-yochai» exceptional duty → duty → exceptional ∧ shimon «shimon-bar-yochai» exceptional duty ∧ ¬baseline duty := by
  unfold baseline shimon at *
  grind

end Talmud.ExceptionalBirthCase
