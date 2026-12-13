import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 51b:2-3. Ulla distinguishes Torah-level redemption from the decree and Rav Nahman reports alternative attributions for redemption on payment.
MODEL: For the five-sela note let p count sela actually paid and let r select the restrictive ruling. Distinguish clearing the debt from achieving redemption by this procedure alone, leaving the minority’s identity undecided.
-/
namespace Talmud.SignedDebtRedemption
open Catalog

def test (v w : Person) (r : Prop) (p c : Nat) := v=«ulla» ∧ w=«rav-nachman-b-yaakov» ∧ (p≤5 ∧ c=5-p ∧ (r ∨ p<5))

theorem criterion (p c : Nat) :
    test «ulla» «rav-nachman-b-yaakov» True p c ∧ ¬test «ulla» «rav-nachman-b-yaakov» False p c ↔ p=5 ∧ c=0 := by
  simp [test,«ulla»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (p c d : Nat) (q : test «ulla» «rav-nachman-b-yaakov» False p c) :
    test «ulla» «rav-nachman-b-yaakov» False (p+d) (c-d) ↔ d<c := by
  simp [test,«ulla»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.SignedDebtRedemption
