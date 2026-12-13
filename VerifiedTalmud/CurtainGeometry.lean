import VerifiedTalmud.Catalog

namespace Talmud.CurtainGeometry
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 5:1:1.
MODELING: Read Yose against the anonymous two curtains a cubit apart. Count only gaps between adjacent curtains and use the stated width for the pair. No inference about curtain thickness. -/

def one (p : Person) (count : Nat) := p=«rabbi-yose-b-chalafta» ∧ count=1

def pair (count : Nat) := count=2

def model (count : Nat) (gaps : Nat) (length : Nat) := 0<count ∧ gaps+1=count ∧ length=gaps

theorem diagnosticSpace (count : Nat) (gaps : Nat) (length : Nat) : model count gaps length → one «rabbi-yose-b-chalafta» count ∨ pair count → (0<length ↔ pair count ∧ length=1) := by
  unfold one pair model at *
  grind

theorem effectOfRemoval (count : Nat) (gaps : Nat) (length : Nat) : model count gaps length → pair count → ∀ n g d : Nat, one «rabbi-yose-b-chalafta» n → model n g d → g=0 ∧ d+1=length := by
  unfold one pair model at *
  grind

end Talmud.CurtainGeometry
