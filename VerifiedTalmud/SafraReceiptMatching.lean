import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 171b:15-16. Rav Safra instructs scribes to use the instrument’s date if known and otherwise leave the receipt undated.
MODEL: For one debt, assume a receipt can counter the note if it is undated or if its date matches that note. Compare against filling in an earlier repayment date. The flag selects a dated receipt.
-/
namespace Talmud.SafraReceiptMatching
open Catalog

def test (v : Person) (k : Prop) (n d : Nat) := v=«rav-safra» ∧ ((k → n=d))

theorem criterion (n p : Nat) (q : p<n) :
    (test «rav-safra» False n p ∧ ¬test «rav-safra» True n p) ∧ test «rav-safra» True n n := by
  simp [test] at * <;> grind

theorem boundary (n m d : Nat) (k : Prop) (q : n≠m) :
    test «rav-safra» k n d ∧ test «rav-safra» k m d ↔ ¬k := by
  simp [test] at * <;> grind

end Talmud.SafraReceiptMatching
