import VerifiedTalmud.Catalog

namespace Talmud.JosephJudah
open Catalog

/- SOURCE: Sotah 36b:10.
MODELING: Contrast one added divine letter for Joseph with full representation in Judah, using the English four-letter gloss. Counts are not lengths of the names. -/

def privateCase (p : Person) (added : Nat) := p=«joseph» ∧ added=1

def publicCase (p : Person) (represented : Nat) (divine : Nat) := p=«judah» ∧ represented=divine

theorem generalContrast (added : Nat) (represented : Nat) (divine : Nat) : privateCase «joseph» added → publicCase «judah» represented divine → divine>1 → added<represented := by
  unfold privateCase publicCase at *
  grind

theorem fourLetterReading (added : Nat) (represented : Nat) (divine : Nat) : privateCase «joseph» added → publicCase «judah» represented divine → divine=4 → represented-added=3 := by
  unfold privateCase publicCase at *
  grind

end Talmud.JosephJudah
