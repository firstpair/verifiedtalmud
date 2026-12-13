import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 8b:9-10. Rav Nahman’s derivation concerns authority, and the appointment of brothers by Rabbi illustrates the distinction from trust.
MODEL: Compare the two-person authority threshold with one unit of fiduciary trust. Illustrate a pair of brothers as one unit of trust, keeping actual headcount for authority. The second flag indicates one related pair.
-/
namespace Talmud.CharityAuthorityQuorum
open Catalog

def test (v w : Person) (a k : Prop) (n : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rabi» ∧ ((a → 2≤n) ∧ (k → 2≤n) ∧ 1≤n ∧ (k → 1≤n-1))

theorem criterion (n : Nat) :
    test «rav-nachman-b-yaakov» «rabi» False False n ∧ ¬test «rav-nachman-b-yaakov» «rabi» True False n ↔ n=1 := by
  simp [test,«rav-nachman-b-yaakov»,«rabi»] at * <;> grind

theorem boundary (n : Nat) (h : test «rav-nachman-b-yaakov» «rabi» True True n) :
    test «rav-nachman-b-yaakov» «rabi» False False (n-1) ∧ (¬test «rav-nachman-b-yaakov» «rabi» True False (n-1) ↔ n=2) := by
  simp [test,«rav-nachman-b-yaakov»,«rabi»] at * <;> grind

end Talmud.CharityAuthorityQuorum
