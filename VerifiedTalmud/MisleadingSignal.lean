import VerifiedTalmud.Catalog

namespace Talmud.MisleadingSignal
open Catalog

/- SOURCE: Yevamot 105a:4–5.
MODELING: Represent the objection attributed to Akiva using a cue’s position in the ordinary order. Confusion denotes the stated risk, not actual observation. -/

def reason (p : Person) (early : Prop) (late : Prop) (confused : Prop) := p=Person.akiva ∧ (confused ↔ late ∧ ¬early)

def overbroad (late : Prop) (confused : Prop) := confused ↔ late

theorem recitationObjection (early : Prop) (late : Prop) (confused : Prop) : reason Person.akiva early late confused → (¬overbroad late confused ↔ early ∧ late) := by
  unfold reason overbroad at *
  grind

theorem lateObservation (early : Prop) (late : Prop) (confused : Prop) : reason Person.akiva early late confused → late → (confused ↔ ¬early) := by
  unfold reason at *
  grind

end Talmud.MisleadingSignal
