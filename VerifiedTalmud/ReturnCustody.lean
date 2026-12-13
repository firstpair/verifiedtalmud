import VerifiedTalmud.Catalog

namespace Talmud.ReturnCustody
open Catalog
set_option autoImplicit false

def borrower (p : Person) (during : Prop) :=
  p = «rav-chisda» ∧ during

def liable (p : Person) (during paidRisk : Prop) :=
  borrower «rav-chisda» during ∨ (p = «amemar» ∧ paidRisk)

theorem survives (during risk : Prop) :
    (liable «amemar» during risk ∧ ¬borrower «rav-chisda» during) ↔
      risk ∧ ¬during := by
  unfold liable borrower
  grind

theorem accidentTest (during : Prop) :
    (liable «amemar» during False ↔ liable «amemar» during True) ↔ during := by
  simp [liable, borrower]

end Talmud.ReturnCustody
