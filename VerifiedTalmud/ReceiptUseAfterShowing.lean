import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 78b:6. Rabbi Yehuda retains liability after presenting the receipt because it is still needed.
MODEL: Count cases before presentation and already presented receipts still needed or no longer needed. Compare the initial cutoff with continued use.
-/
namespace Talmud.ReceiptUseAfterShowing
open Catalog

def test (v : Person) (b u n x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (x=b+u ∧ x≤b+u+n)

theorem criterion (b u n x : Nat) (h : test «rabbi-yehudah-b-ilai» b u n x) :
    x-b=u ∧ b+u+n-x=n := by
  simp [test] at * <;> grind

theorem boundary (b u n x k : Nat) (h : test «rabbi-yehudah-b-ilai» b u n x) (q : k≤b) :
    test «rabbi-yehudah-b-ilai» (b-k) (u+k) n x ∧ (test «rabbi-yehudah-b-ilai» (b-k) u (n+k) x ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.ReceiptUseAfterShowing
