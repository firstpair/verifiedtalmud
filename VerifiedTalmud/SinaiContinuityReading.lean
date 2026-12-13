import VerifiedTalmud.Catalog

namespace Talmud.SinaiContinuityReading
open Catalog

/- SOURCE: Chagigah 6b:1–2.
MODELING: Test the objection assuming a single continuing offering cannot change its required details. Read Akiva's chronology as supplying the details at both stages. -/

def continuity (same : Prop) (early : Prop) (late : Prop) := same → (early ↔ late)

def akiva (p : Person) (early : Prop) (late : Prop) := p=Person.akiva ∧ early ∧ late

theorem twoChronologies (same : Prop) (early : Prop) (late : Prop) : late → same → (continuity same early late ↔ akiva Person.akiva early late) := by
  unfold continuity akiva at *
  grind

theorem scopeOfObjection (same : Prop) (early : Prop) (late : Prop) : late → (¬continuity same early late ↔ same ∧ ¬early) := by
  unfold continuity at *
  grind

end Talmud.SinaiContinuityReading
