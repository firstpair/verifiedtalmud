import VerifiedTalmud.Catalog

namespace Talmud.FreightCredit
open Catalog

/- SOURCE: Bava Metzia 79b:2.
MODELING: Pappa distinguishes both objects specified from both unspecified. Set rent to twice an integral half. Count money the shipowner ultimately retains with prepayment capped at full rent. -/

def keeps (p : Person) (specific : Bool) (paid half : Nat) := if p=«rav-pappa» ∧ specific=true then paid else half

theorem same (n h : Nat) : keeps «rav-pappa» true n h=keeps «rav-pappa» false n h ↔ n=h := by
  simp [keeps]

theorem refund (n h : Nat) (lo : h≤n) (hi : n≤2*h) : n-(n-h)=keeps «rav-pappa» false n h ∧ n-h≤h := by
  simp [keeps]; omega

end Talmud.FreightCredit
