import VerifiedTalmud.Catalog

namespace Talmud.ThreePairCompletion
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 5:4:11.
MODELING: For three pairs used in succession, compare Zeira’s participation criterion with Hila’s completion criterion for the companion. Number the pairs from one. -/

def participates (p : Person) (indexPair : Nat) := p=«rav-zera» ∧ 1≤indexPair ∧ indexPair≤3

def finishes (p : Person) (indexPair : Nat) := p=«rabbi-ila-jerusalem» ∧ indexPair=3

theorem disputedPairs (indexPair : Nat) : participates «rav-zera» indexPair ∧ ¬finishes «rabbi-ila-jerusalem» indexPair ↔ indexPair=1 ∨ indexPair=2 := by
  unfold participates finishes at *
  grind

theorem lastCommonCase (indexPair : Nat) : participates «rav-zera» indexPair ∧ ¬participates «rav-zera» (indexPair+1) ↔ finishes «rabbi-ila-jerusalem» indexPair := by
  unfold participates finishes at *
  grind

end Talmud.ThreePairCompletion
