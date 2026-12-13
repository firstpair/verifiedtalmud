import VerifiedTalmud.Catalog

namespace Talmud.SuspendedLeaven
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:6:3.
MODELING: Judah identifies two agreements and the disputed suspended status. Keep the schools separate from their founders. Model Elijah’s possible testimony as a reason offered for waiting, without asserting that he appears. -/

inductive Status where | pure | impure | held deriving DecidableEq
def burn (reporter : Person) (hillelSchool : Prop) (s : Status) :=
  reporter = «rabbi-yehudah-b-ilai» ∧ (s=.impure ∨ (s=.held ∧ hillelSchool))
def waitFor (witness : Person) (possible : Prop) (s : Status) :=
  witness = «elijah» ∧ s=.held ∧ possible

theorem split (s : Status) :
    (burn «rabbi-yehudah-b-ilai» True s ∧ ¬burn «rabbi-yehudah-b-ilai» False s) ↔ s=.held := by
  cases s <;> simp [burn]

theorem explanation (s : Status) (p : Prop) :
    (waitFor «elijah» p s ∧ burn «rabbi-yehudah-b-ilai» True s) ↔
      p ∧ burn «rabbi-yehudah-b-ilai» True s ∧ ¬burn «rabbi-yehudah-b-ilai» False s := by
  cases s <;> simp [waitFor,burn]

theorem robust (s : Status) : (∀ b, burn «rabbi-yehudah-b-ilai» b s) ↔ s=.impure := by
  constructor
  · intro h
    simpa [burn] using h False
  · intro h b
    simp [burn,h]

end Talmud.SuspendedLeaven
