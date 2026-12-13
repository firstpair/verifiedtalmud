import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 60b:2-4. Elazar puts most Torah in writing. Yoḥanan assigns the majority to oral transmission. The replies distinguish quantity from difficulty.
MODEL: Assume a common unit count and disjoint channels. No corpus census or relative teaching difficulty is implied.
-/
namespace Talmud.OralWrittenMajorities
open Catalog

def test (v : Person) (written oral : Nat) := v=«rabbi-elazar-b-pedat» ∧ oral<written ∨ v=«rabbi-yochanan-b-napacha» ∧ written<oral

theorem criterion (w o : Nat) :
    (¬test «rabbi-elazar-b-pedat» w o ∧ ¬test «rabbi-yochanan-b-napacha» w o) ↔ w+o=2*w := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (w o k : Nat) (_h : test «rabbi-elazar-b-pedat» w o) (_k : k≤w) :
    test «rabbi-yochanan-b-napacha» (w-k) (o+k) ↔ w-o<2*k := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.OralWrittenMajorities
