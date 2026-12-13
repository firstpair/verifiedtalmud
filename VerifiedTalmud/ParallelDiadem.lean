import VerifiedTalmud.Catalog

namespace Talmud.ParallelDiadem
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:7:4.
MODELING: Compare the proposed officer exclusion with Rav Hisda’s reported parity inference for doubtful grave impurity. The variables concern acceptance only. -/

def equalCases (p : Person) (owner : Prop) (officer : Prop) (nazirOwner : Prop) (nazirOfficer : Prop) := p=«rav-chisda» ∧ (owner ↔ nazirOwner) ∧ (officer ↔ nazirOfficer)

def excluded (nazirOwner : Prop) (nazirOfficer : Prop) := nazirOwner ∧ ¬nazirOfficer

theorem parityTransfer (owner : Prop) (officer : Prop) (nazirOwner : Prop) (nazirOfficer : Prop) : equalCases «rav-chisda» owner officer nazirOwner nazirOfficer → (excluded nazirOwner nazirOfficer ↔ owner ∧ ¬officer) := by
  unfold equalCases excluded at *
  grind

theorem inclusiveReading (owner : Prop) (officer : Prop) (nazirOwner : Prop) (nazirOfficer : Prop) : equalCases «rav-chisda» owner officer nazirOwner nazirOfficer → owner → officer → nazirOwner ∧ nazirOfficer ∧ ¬excluded nazirOwner nazirOfficer := by
  unfold equalCases excluded at *
  grind

end Talmud.ParallelDiadem
