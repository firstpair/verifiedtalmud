import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 18a:1-5. The response to the objection against Rav Huna distinguishes a one-day offset from simultaneous acceptance of two terms.
MODEL: After dissolution compare credit toward the second term with and without the one-day lag, capped at the required term length.
-/
namespace Talmud.OffsetVows
open Catalog

def test (v : Person) (length served lag : Nat) := if v=«rav-huna» then length-(served-lag) else 0

theorem difference (n s : Nat) :
    test «rav-huna» n s 0 < test «rav-huna» n s 1 ↔ 0<s ∧ s≤n := by
  simp [test] at * <;> omega

theorem fullCredit (n : Nat) (h : 0<n) :
    test «rav-huna» n n 1=1 ∧ test «rav-huna» n n 0=0 ∧ test «rav-huna» n (n+1) 1=0 := by
  simp [test] at * <;> omega

end Talmud.OffsetVows
