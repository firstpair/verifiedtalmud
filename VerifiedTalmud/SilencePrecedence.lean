import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 71b:9-10. Rav’s reference to silence is explained by examining who falls silent, following the comparative practice just described.
MODEL: Model the order of silence alone. No inference about anyone’s actual lineage.
-/
namespace Talmud.SilencePrecedence
open Catalog

def test (v : Person) (left right : Nat) := v=«rav» ∧ left<right

theorem criterion (a b c : Nat) (h : test «rav» a b) (k : test «rav» b c) :
    test «rav» a c ∧ 2≤c-a := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    ¬test «rav» a b ∧ ¬test «rav» b a ↔ a=b := by
  simp [test] at * <;> grind

end Talmud.SilencePrecedence
