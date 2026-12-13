import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 69a:7-11. Rabbi Jeremiah’s inquiry rejects strict matching of each parental limb to the corresponding offspring limb.
MODEL: Test the two predicted transmissions used in the reductio. This formalizes an argument in the text, not an empirical law or a legal resolution of the remaining question.
-/
namespace Talmud.LimbInheritanceTest
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rabbi-yirmeyah» ∧ ((a → b) ∧ (c → d))

theorem criterion (a b c d : Prop) :
    ¬test «rabbi-yirmeyah» a b c d ↔ a ∧ ¬b ∨ c ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (q : test «rabbi-yirmeyah» a b c d) (h : a ∨ c) (k : ¬b) :
    c ∧ d ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.LimbInheritanceTest
