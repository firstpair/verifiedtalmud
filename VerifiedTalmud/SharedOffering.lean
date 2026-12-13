import VerifiedTalmud.Catalog

namespace Talmud.SharedOffering
open Catalog
set_option autoImplicit false

/-! The hypothetical majority-of-a-city case differs from
a communal error following an erroneous court ruling. -/
inductive Form where | bull | paired | male | female | reversed
  deriving DecidableEq

inductive Stage where | objection | response
def speaker : Stage → Option Person
  | .objection => some «rav-hilkiya-from-hagronya»
  | .response => none

def available (s : Stage) (f : Form) :=
  f ≠ .reversed ∨ s = .response

/-- A hypothetical distinct form cannot be one of the three
already assigned elsewhere, nor the individual offering. -/
def distinctForm (f : Form) :=
  f ≠ .bull ∧ f ≠ .paired ∧ f ≠ .male ∧ f ≠ .female

theorem exhaustion (f : Form) :
    distinctForm f ↔ f = .reversed := by
  cases f <;> simp [distinctForm]

theorem challenge (s : Stage) :
    (¬∃ f, available s f ∧ distinctForm f) ↔
    speaker s = some «rav-hilkiya-from-hagronya» := by
  cases s <;> simp [exhaustion,available,speaker]

/-- None means an unsatisfied obligation for which no remedy is
specified, not exemption. -/
def prior (s : Stage) (o : Option Form) :=
  ∀ f, o = some f → available s f ∧ (f = .female ∨ distinctForm f)

theorem actual_remedy (o : Option Form) :
    prior .objection o ∧ o ≠ none ↔ o = some .female := by
  cases o with
  | none => simp
  | some f =>
    cases f <;> simp [prior,available,distinctForm]

theorem two_alternatives (o : Option Form) :
    prior .response o ∧ o ≠ some .female ↔ o = none ∨ o = some .reversed := by
  cases o with
  | none => simp [prior]
  | some f =>
    cases f <;> simp [prior,available,distinctForm]

theorem missing_remedy :
    (∀ s, prior s none) ∧ none ≠ some Form.female := by
  simp [prior]

end Talmud.SharedOffering
