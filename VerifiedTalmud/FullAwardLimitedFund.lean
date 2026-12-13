import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 42b:7-8. Rabbi Zeira cites Rabbi Akiva’s limitation of payment to the ox despite full assessment of the excess harm.
MODEL: For the cited injury ruling, pay the lesser of the full award and the available value of the ox. Do not infer liability for the separate case raised in the objection.
-/
namespace Talmud.FullAwardLimitedFund
open Catalog

def test (v w : Person) (a x p : Nat) := v=«rav-zera» ∧ w=«rabbi-akiva» ∧ (p=min a x)

theorem criterion (a x p : Nat) (h : test «rav-zera» «rabbi-akiva» a x p) :
    a-p=a-x ∧ (p<a ↔ x<a) := by
  simp [test] at * <;> omega

theorem boundary (a x p q k : Nat) (h : test «rav-zera» «rabbi-akiva» a x p) (r : test «rav-zera» «rabbi-akiva» (a+k) x q) :
    q-p=min k (x-p) := by
  simp [test] at * <;> omega

end Talmud.FullAwardLimitedFund
