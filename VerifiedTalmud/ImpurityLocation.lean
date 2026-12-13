import VerifiedTalmud.Catalog

namespace Talmud.ImpurityLocation
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 8:3:2.
MODELING: Compare the schools’ quoted burning-place rules with Akiva’s same-location test. True means burning inside. Primary refers to an original source of impurity. No attribution to the founders. -/

def shammaiSchool (primary : Prop) (inside : Prop) := ¬primary ∨ inside

def hillelSchool (primary : Prop) (inside : Prop) := ¬primary ∧ inside

def samePlace (p : Person) (inside : Prop) := p=Person.akiva ∧ inside

theorem agreementCases (primary : Prop) (inside : Prop) : (shammaiSchool primary inside ↔ hillelSchool primary inside) ↔ ¬(primary ↔ inside) := by
  unfold shammaiSchool hillelSchool at *
  grind

theorem intermediateRule (primary : Prop) (inside : Prop) : ((samePlace Person.akiva inside ↔ shammaiSchool primary inside) ∨ (samePlace Person.akiva inside ↔ hillelSchool primary inside)) ∧ (¬(shammaiSchool primary inside ↔ hillelSchool primary inside) → ((samePlace Person.akiva inside ↔ shammaiSchool primary inside) ↔ inside)) := by
  unfold shammaiSchool hillelSchool samePlace at *
  grind

end Talmud.ImpurityLocation
