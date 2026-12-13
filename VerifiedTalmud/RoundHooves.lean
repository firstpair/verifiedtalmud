import VerifiedTalmud.Catalog

namespace Talmud.RoundHooves
open Catalog

/- SOURCE: Bekhorot 40a:13.
MODELING: Count observations with the hoof blemish, distinguishing round split, round unsplit and other cases. Compare Pappa’s correction with the rejected narrow test. -/

def wide (p : Person) (roundSplit : Nat) (roundWhole : Nat) (due : Nat) := p=«rav-pappa» ∧ due=roundSplit+roundWhole

def strictCase (roundWhole : Nat) (due : Nat) := due=roundWhole

theorem recoveredSplitCount (roundSplit : Nat) (roundWhole : Nat) (due : Nat) : wide «rav-pappa» roundSplit roundWhole due → due-roundWhole=roundSplit ∧ (strictCase roundWhole due ↔ roundSplit=0) := by
  unfold wide strictCase at *
  grind

theorem majorityConsequence (roundSplit : Nat) (roundWhole : Nat) (other : Nat) (due : Nat) : wide «rav-pappa» roundSplit roundWhole due → (2*due>roundSplit+roundWhole+other ↔ roundSplit+roundWhole>other) := by
  unfold wide at *
  grind

end Talmud.RoundHooves
