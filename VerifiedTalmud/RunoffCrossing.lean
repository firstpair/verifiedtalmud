import VerifiedTalmud.Catalog

namespace Talmud.RunoffCrossing
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 10:5:4.
MODELING: Compare crossing at initial deposition with subsequent runoff, taking public and private as complementary. Apply Yose ben Abun's extension for the private start and the preceding rule for a public start. -/

def direct (startPrivate : Prop) (landsPrivate : Prop) := ¬(startPrivate ↔ landsPrivate)

def broader (p : Person) (startPrivate : Prop) (landsPrivate : Prop) (endsPrivate : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (¬(startPrivate ↔ landsPrivate) ∨ ¬(landsPrivate ↔ endsPrivate))

theorem laterCrossing (startPrivate : Prop) (landsPrivate : Prop) (endsPrivate : Prop) : broader «rebbi-yose-b-rebbu-abun» startPrivate landsPrivate endsPrivate ∧ ¬direct startPrivate landsPrivate ↔ (startPrivate ↔ landsPrivate) ∧ ¬(startPrivate ↔ endsPrivate) := by
  unfold direct broader at *
  grind

theorem returnDoesNotEraseACrossing (startPrivate : Prop) (landsPrivate : Prop) (endsPrivate : Prop) : (startPrivate ↔ endsPrivate) → (broader «rebbi-yose-b-rebbu-abun» startPrivate landsPrivate endsPrivate ↔ direct startPrivate landsPrivate) := by
  unfold direct broader at *
  grind

end Talmud.RunoffCrossing
