import VerifiedTalmud.Catalog

namespace Talmud.MyrtleOverhang
open Catalog

/- SOURCE: Sukkah 32b:3.
MODELING: Shmuel’s minima and stated aim. Distinguish nominal minima from literal projection over a particular longer myrtle. -/

def lengths (p : Person) (myrtle : Nat) (willow : Nat) (palm : Nat) := p=«shmuel-(amora)» ∧ myrtle≥3 ∧ willow≥3 ∧ palm≥4

def projects (myrtle : Nat) (palm : Nat) := myrtle+1≤palm

theorem atMinimumLengths (myrtle : Nat) (willow : Nat) (palm : Nat) : lengths «shmuel-(amora)» myrtle willow palm → palm=4 → (projects myrtle palm ↔ myrtle=3) := by
  unfold lengths projects at *
  grind

theorem longerMyrtle  : lengths «shmuel-(amora)» 4 3 4 ∧ ¬projects 4 4 := by
  unfold lengths projects at *
  grind

end Talmud.MyrtleOverhang
