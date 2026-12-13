import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 88a:12. Rav distinguishes one witness from two. The answer limits discussion to an unrecognized returnee.
MODEL: Test only when the attempted defense of remaining can invoke this answer, before further objections. One or two witnesses only.
-/
namespace Talmud.ReturnIdentification
open Catalog

def test (v : Person) (witnesses : Nat) (known : Prop) := v=«rav» ∧ witnesses=2 ∧ ¬known

theorem increment (n : Nat) (k : Prop) :
    (test «rav» (n+1) k ∧ ¬test «rav» n k) ↔ n=1 ∧ ¬k := by
  simp [test] at * <;> grind

theorem contrast (n : Nat) (k : Prop) (h : n=1 ∨ n=2) :
    (¬test «rav» n k ∧ ¬test «rav» n (¬k)) ↔ n=1 := by
  simp [test] at * <;> grind

end Talmud.ReturnIdentification
