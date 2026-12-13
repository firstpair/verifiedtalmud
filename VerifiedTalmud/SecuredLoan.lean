import VerifiedTalmud.Catalog

namespace Talmud.SecuredLoan
open Catalog

/- SOURCE: Kiddushin 19a:15.
MODELING: Nahman’s precedent concerns an existing loan with security. Track the presence of a positive claim and retained pledge as the two facts needed to invoke it. No inference about unsecured alternatives. -/

def secured (p : Person) (loan : Nat) (repaid : Nat) (pledge : Prop) := p=«rav-nachman-b-yaakov» ∧ (repaid<loan ∧ pledge)

theorem criterion (loan : Nat) (repaid : Nat) (pledge : Prop) : secured «rav-nachman-b-yaakov» loan repaid True ∧ ¬secured «rav-nachman-b-yaakov» loan repaid pledge ↔ repaid<loan ∧ ¬pledge := by
  unfold secured at *
  grind

theorem consequence (loan : Nat) (repaid : Nat) (pledge : Prop) : secured «rav-nachman-b-yaakov» loan repaid pledge ∧ ¬secured «rav-nachman-b-yaakov» loan (repaid+1) pledge ↔ pledge ∧ loan=repaid+1 := by
  unfold secured at *
  grind

end Talmud.SecuredLoan
