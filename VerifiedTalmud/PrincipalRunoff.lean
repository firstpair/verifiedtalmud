import VerifiedTalmud.Catalog

namespace Talmud.PrincipalRunoff
open Catalog

/- SOURCE: Bava Metzia 70a:7.
MODELING: Formalize Rabba’s objection to Rav Yosef’s first custodial proposal. Each distribution consumes one zuz with no receipts, fees or replenishment. -/

def exhausted (p : Person) (principal payouts : Nat) :=
 p=«rav-yosef-b-chiyya» ∧ principal-payouts=0

theorem last (n k : Nat) : ¬exhausted «rav-yosef-b-chiyya» n k ∧ exhausted «rav-yosef-b-chiyya» n (k+1) ↔ n=k+1 := by
  unfold exhausted at *
  grind

theorem stages (n a b : Nat) : exhausted «rav-yosef-b-chiyya» (n-a) b ↔ exhausted «rav-yosef-b-chiyya» n (a+b) := by
  unfold exhausted at *
  grind

end Talmud.PrincipalRunoff
