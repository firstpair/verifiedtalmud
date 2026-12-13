import VerifiedTalmud.Catalog

namespace Talmud.RepudiationDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:1:6.
MODELING: Compare the initial objection to Yohanan and the proposed resolution in the specified maturity case. Distinguish contracting a betrothal from repudiating one on another's behalf. -/

def contract (p : Person) (fatherContracts : Prop) (selfContracts : Prop) := p=«rabbi-yochanan-b-napacha» ∧ fatherContracts ∧ ¬selfContracts

def report (fatherRefuses : Prop) (selfRefuses : Prop) := fatherRefuses ∧ ¬selfRefuses

def objection (selfContracts : Prop) (fatherRefuses : Prop) := ¬selfContracts → ¬fatherRefuses

theorem rejectedBridge (fatherContracts : Prop) (selfContracts : Prop) (fatherRefuses : Prop) (selfRefuses : Prop) : contract «rabbi-yochanan-b-napacha» fatherContracts selfContracts → report fatherRefuses selfRefuses → ¬objection selfContracts fatherRefuses := by
  unfold contract report objection at *
  grind

theorem consistentResolution (fatherContracts : Prop) (selfContracts : Prop) (fatherRefuses : Prop) (selfRefuses : Prop) : contract «rabbi-yochanan-b-napacha» fatherContracts selfContracts → (report fatherRefuses selfRefuses ↔ ((fatherContracts ↔ fatherRefuses) ∧ (selfContracts ↔ selfRefuses))) := by
  unfold contract report at *
  grind

end Talmud.RepudiationDistinction
