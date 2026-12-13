import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:8:4. Rabbi Zeira appears among transmitters of Shmuel’s authorization of three people able to find an opening.
MODEL: Compare the initial reading restricted to absence of an elder with the Caesarea extension. Count qualified people available to select a panel, not all bystanders.
-/
namespace Talmud.ThreeOpeningExperts
open Catalog

def test (v w : Person) (r e : Prop) (n : Nat) := v=«rav-zera» ∧ w=«shmuel-(amora)» ∧ (3≤n ∧ (r → ¬e))

theorem criterion (e : Prop) (n : Nat) :
    (test «rav-zera» «shmuel-(amora)» False e n ∧ ¬test «rav-zera» «shmuel-(amora)» True e n) ↔ e ∧ 3≤n := by
  simp [test,«rav-zera»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r e : Prop) (n k : Nat) (q : test «rav-zera» «shmuel-(amora)» r e n) :
    test «rav-zera» «shmuel-(amora)» r e (n-k) ↔ k≤n-3 := by
  simp [test,«rav-zera»,«shmuel-(amora)»] at * <;> grind

end Talmud.ThreeOpeningExperts
