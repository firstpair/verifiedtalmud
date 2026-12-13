import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 84b:12-14. The Gemara asks which cases show that Shmuel’s statement adds something beyond majority, equality and fixed-location reasoning.
MODEL: Formalize redundancy of those three grounds in the initial question only. Leave subsequent distinctions about migration open. This is not a rescue rule.
-/
namespace Talmud.FixedGroupQuestion
open Catalog

def test (v : Person) (favored other : Nat) (fixed : Prop) := v=«shmuel-(amora)» ∧ 0<favored ∧ ¬(other<favored ∨ favored=other ∨ fixed)

theorem distinction (a b : Nat) (f : Prop) :
    test «shmuel-(amora)» a b f ↔ 0<a ∧ a<b ∧ ¬f := by
  simp [test] at * <;> grind

theorem ten (a b : Nat) (h : a+b=10) :
    test «shmuel-(amora)» a b False ↔ 1≤a ∧ a≤4 := by
  simp [test] at * <;> omega

end Talmud.FixedGroupQuestion
