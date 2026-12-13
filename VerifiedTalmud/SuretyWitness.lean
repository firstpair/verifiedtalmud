import VerifiedTalmud.Catalog

namespace Talmud.SuretyWitness
open Catalog
set_option autoImplicit false

/- Test only the kinship issue. Exposure is possible recourse,
   not a prediction of the borrower's actual ability to pay. -/
def excluded (p : Person) (direct surety recourse : Prop) :=
  (p = «rav-pappa» ∧ direct) ∨
  (p = «rav-huna-b-r-yehoshua» ∧ (direct ∨ (surety ∧ recourse)))

theorem disagreement (d s r : Prop) :
    excluded «rav-huna-b-r-yehoshua» d s r ∧ ¬excluded «rav-pappa» d s r ↔
      ¬d ∧ s ∧ r := by
  have h : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  simp [excluded,h,Ne.symm h]
  grind

theorem counterfactual (related : Prop) (debt : Nat) :
    excluded «rav-huna-b-r-yehoshua» False related (∃ assets : Nat, assets < debt)
      ↔ related ∧ debt > 0 := by
  have h : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  have zero : (∃ assets : Nat, assets < debt) ↔ debt > 0 := by
    constructor
    · rintro ⟨a,k⟩
      omega
    · exact fun pos => ⟨0,pos⟩
  simp [excluded,Ne.symm h,zero]

theorem universal_agreement (r : Prop) :
    (∀ d s, excluded «rav-pappa» d s r ↔ excluded «rav-huna-b-r-yehoshua» d s r)
      ↔ ¬r := by
  have h : «rav-pappa» ≠ «rav-huna-b-r-yehoshua» := by decide
  constructor
  · intro all
    have := all False True
    simp [excluded,h,Ne.symm h] at this
    exact this
  · intro no d s
    simp [excluded,h,Ne.symm h,no]

end Talmud.SuretyWitness
