import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 51a:12. Rabbi Yehuda’s receipt examples reduce two hundred by one hundred and one hundred by fifty.
MODEL: Combine independent examples for bookkeeping. Acknowledgment is separate from actual payment.
-/
namespace Talmud.ReceiptBalances
open Catalog

def test (v : Person) (large small net : Nat) := v=«rabbi-yehudah-b-ilai» ∧ net+100*large+50*small=200*large+100*small

theorem ratio (a b n : Nat) (h : test «rabbi-yehudah-b-ilai» a b n) :
    2*n=200*a+100*b ∧ n%50=0 := by
  simp [test] at * <;> omega

theorem reconstruction (a b c d n : Nat) (h : test «rabbi-yehudah-b-ilai» a b n) (k : test «rabbi-yehudah-b-ilai» c d n) (t : a+b=c+d) :
    a=c ∧ b=d := by
  simp [test] at * <;> omega

end Talmud.ReceiptBalances
