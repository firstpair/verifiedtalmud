import VerifiedTalmud.Catalog

namespace Talmud.HammerPeriod
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:5:19.
MODELING: Compare the opening interpretation of the phrase up to his days with Hasida's accepted alternative. Test elapsed times strictly before the proposed endpoint. -/

def early (beginning : Nat) (tick : Nat) := tick<beginning

def late (p : Person) (ending : Nat) (tick : Nat) := p=«rebbi-hasida» ∧ tick<ending

theorem divergentInterval (beginning : Nat) (ending : Nat) (tick : Nat) : late «rebbi-hasida» ending tick ∧ ¬early beginning tick ↔ beginning≤tick ∧ tick<ending := by
  unfold early late at *
  grind

theorem recoveringLength (beginning : Nat) (ending : Nat) : beginning≤ending → (∀ t, early beginning t ↔ late «rebbi-hasida» ending t) → ending=beginning := by
  unfold early late
  intro h eq
  specialize eq beginning
  grind

end Talmud.HammerPeriod
