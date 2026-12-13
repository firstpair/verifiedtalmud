import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 79b:1-3. The Gemara reconciles assignment of offspring with payment to the wife by separating produce from its own secondary yield.
MODEL: Count principal units for offspring and an equal additional payment under the stated double payment. Distinguish attribution of primary value from the extra amount. No account of a sale or subsequent divorce.
-/
namespace Talmud.UsufructSecondaryYield
open Catalog

def test (x h w : Nat) := h=x ∧ h+w=2*x

theorem criterion (x h w : Nat) (q : test x h w) :
    w=h ∧ (w=0 ↔ x=0) := by
  simp [test] at * <;> grind

theorem boundary (x h w k : Nat) (q : test x h w) (p : k≤w) :
    test x (h+k) (w-k) ↔ k=0 := by
  simp [test] at * <;> grind

end Talmud.UsufructSecondaryYield
