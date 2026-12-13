import VerifiedTalmud.Catalog

namespace Talmud.FineCounterexample
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:1:3.
MODELING: Yose’s argument from the known fine against an alternative classification. Distinguish exclusion of one explanation from proof of the other. -/

def test (servitude : Prop) (fine : Prop) := servitude → ¬fine

def choice (family : Prop) (servitude : Prop) := family ∨ servitude

theorem excludedAccount (servitude : Prop) (fine : Prop) : test servitude fine → fine → ¬servitude := by
  unfold test at *
  grind

theorem needAlternatives (family : Prop) (servitude : Prop) (fine : Prop) : test servitude fine → fine → (choice family servitude ↔ family) := by
  unfold test choice at *
  grind

end Talmud.FineCounterexample
