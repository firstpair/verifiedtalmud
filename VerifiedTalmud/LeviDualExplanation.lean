import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 22b:17-18. Rabbi Elazar’s account of Levi and the incident before Rabbi are both credited in the reply.
MODEL: Represent both as contributing explanations. Distinguish joint attribution from a claim that either explanation excludes the other.
-/
namespace Talmud.LeviDualExplanation
open Catalog

def test (v w : Person) (a b x : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«levi-b-sisi» ∧ (a ∧ b ∧ (x → ¬(a ∧ b)))

theorem criterion (a b x : Prop) (h : test «rabbi-elazar-b-pedat» «levi-b-sisi» a b x) :
    ¬x ∧ ¬(a ↔ ¬b) := by
  simp [test,«rabbi-elazar-b-pedat»,«levi-b-sisi»] at * <;> grind

theorem boundary (a : Prop) :
    (∃ b x, test «rabbi-elazar-b-pedat» «levi-b-sisi» a b x) ↔ a := by
  constructor
  · rintro ⟨b,x,h⟩
    exact h.2.2.1
  · intro h
    exact ⟨True,False,by simp [test,h]⟩

end Talmud.LeviDualExplanation
