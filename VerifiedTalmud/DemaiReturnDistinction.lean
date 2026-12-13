import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 4:1:9. Abun bar Ḥiyya asks Zeira about distinguishing return to the source from return elsewhere. Hebrew says Shimon while English adds Shezur.
MODEL: Analyze the challenged distinction against the uniform negative view without identifying the disputed authority. Count affected returns to separate mixtures.
-/
namespace Talmud.DemaiReturnDistinction
open Catalog

def test (v : Person) (source other affected : Nat) (uniform : Prop) := v=«rav-zera» ∧ (uniform ∧ affected=0 ∨ ¬uniform ∧ affected=source) ∧ affected≤source+other

theorem criterion (s o a b : Nat) (h : test «rav-zera» s o a False) (k : test «rav-zera» s o b True) :
    a-b=s ∧ (a=b ↔ s=0) := by
  simp [test] at * <;> grind

theorem boundary (s o a k : Nat) (h : k≤o) (q : test «rav-zera» s o a False) :
    test «rav-zera» (s+k) (o-k) (a+k) False := by
  simp [test] at * <;> grind

end Talmud.DemaiReturnDistinction
