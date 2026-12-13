import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 63b:18-20. Rabba treats writing a valid but lost writ as completing the assignment. Rav Naḥman insists on delivery.
MODEL: Count valid documents, excluding the mistaken name. Treat successful delivery as ending the commission.
-/
namespace Talmud.RenewedCommission
open Catalog

def test (v : Person) (valid delivered : Nat) := (if v=«rabbah-b-nachmani» then valid else delivered)=0

theorem renew (v d : Nat) :
    (test «rav-nachman-b-yaakov» v d ∧ ¬test «rabbah-b-nachmani» v d) ↔ d=0 ∧ 0<v := by
  simp [test,«rabbah-b-nachmani»,«rav-nachman-b-yaakov»] at * <;> omega

theorem arbitrary (n : Nat) :
    test «rav-nachman-b-yaakov» (n+1) 0 ∧ ¬test «rabbah-b-nachmani» (n+1) 0 := by
  simp [test,«rabbah-b-nachmani»,«rav-nachman-b-yaakov»] at * <;> omega

end Talmud.RenewedCommission
