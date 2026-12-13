import VerifiedTalmud.Catalog

namespace Talmud.NewFundRequirement
open Catalog

/- SOURCE: Yoma 65b:3.
MODELING: In Shmuel's report distinguish ideal public funding on the first of Nisan from discharge after using the old fund. Test only homogeneous purchases with a positive required total. -/

def ideal (p : Person) (newFunds : Nat) (oldFunds : Nat) (total : Nat) := p=«shmuel-(amora)» ∧ 0<total ∧ newFunds=total ∧ oldFunds=0

def discharged (newFunds : Nat) (oldFunds : Nat) (total : Nat) := 0<total ∧ ((newFunds=total ∧ oldFunds=0) ∨ (oldFunds=total ∧ newFunds=0))

theorem missingPreference (newFunds : Nat) (oldFunds : Nat) (total : Nat) : discharged newFunds oldFunds total ∧ ¬ideal «shmuel-(amora)» newFunds oldFunds total ↔ 0<total ∧ oldFunds=total ∧ newFunds=0 := by
  unfold ideal discharged at *
  grind

theorem replacingFunds (newFunds : Nat) (oldFunds : Nat) (total : Nat) : discharged newFunds oldFunds total → ¬ideal «shmuel-(amora)» newFunds oldFunds total → ideal «shmuel-(amora)» oldFunds newFunds total := by
  unfold ideal discharged at *
  grind

end Talmud.NewFundRequirement
