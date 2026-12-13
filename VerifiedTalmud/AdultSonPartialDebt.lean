import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 42a:14-17. The explanation of Rav’s paternal claim separates actual minority from limited knowledge of the father’s affairs.
MODEL: In the reconstructed oath case require an adult heir as claimant and a debtor’s partial admission. Assume a positive original debt d, with r reported repaid and a the outstanding part.
-/
namespace Talmud.AdultSonPartialDebt
open Catalog

def test (v : Person) (u : Prop) (d r a : Nat) := v=«rav» ∧ (u ∧ 0<r ∧ 0<a ∧ r+a=d)

theorem criterion (u : Prop) (d r a : Nat) (h : test «rav» u d r a) :
    2≤d ∧ r<d ∧ a=d-r ∧ ¬test «rav» False d r a := by
  simp [test] at * <;> grind

theorem boundary (d r a k : Nat) (q : test «rav» True d r a) :
    test «rav» True d (r+k) (a-k) ↔ k<a := by
  simp [test] at * <;> omega

end Talmud.AdultSonPartialDebt
