import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22a:8. Rav explains unreadability without a change of script through a substitution illustrated by the encoded inscription.
MODEL: Use the English explanation of atbash. Index the twenty-two letters from one and pair opposite positions.
-/
namespace Talmud.ReflectedAlphabet
open Catalog

def test (v : Person) (plain encoded : Nat) := v=«rav» ∧ 1≤plain ∧ 1≤encoded ∧ plain+encoded=23

theorem criterion (a b : Nat) (h : test «rav» a b) :
    test «rav» b a ∧ a≠b := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «rav» a b) (k : test «rav» c d) :
    (a<c ↔ d<b) ∧ c-a=b-d := by
  simp [test] at * <;> grind

end Talmud.ReflectedAlphabet
