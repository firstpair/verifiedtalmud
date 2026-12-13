import VerifiedTalmud.Catalog

namespace Talmud.WholeRefund
open Catalog

/- SOURCE: Bava Batra 95a:6–7.
MODELING: Huna son of Yehoshua distinguishes an assignment to plant a hundred. More than ten failures means starting anew. Compare replacing all deficient trees with correcting only excess defects. -/

def replaceCount (p : Person) (bad : Nat) := if p=«rav-huna-b-r-yehoshua» ∧ bad>10 then bad else 0

theorem jump : replaceCount «rav-huna-b-r-yehoshua» 10+11=replaceCount «rav-huna-b-r-yehoshua» 11 := by
  rfl

theorem gap (n : Nat) (h : 10<n) (cap : n≤100) : replaceCount «rav-huna-b-r-yehoshua» n-(n-10)=10 ∧ replaceCount «rav-huna-b-r-yehoshua» n≤100 := by
  simp [replaceCount,h]; omega

end Talmud.WholeRefund
