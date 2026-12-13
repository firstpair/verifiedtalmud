import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 110a:16. Rava interprets Moses’ request by distinguishing new creation from bringing the entrance near.
MODEL: Assume the requested change is accounted for by one of the two proposed readings. Novel creation contradicts the no-new-thing constraint, whereas a change of location need not.
-/
namespace Talmud.CreationOrNearness
open Catalog

def test (v w : Person) (n c l : Prop) := v=«rava» ∧ w=«moses» ∧ ((c ∨ l) ∧ (n → ¬c))

theorem criterion (n c l : Prop) (h : test «rava» «moses» n c l) (q : n) :
    l ∧ ¬c := by
  simp [test,«rava»,«moses»] at * <;> grind

theorem boundary (n c l : Prop) (h : test «rava» «moses» n c l) (q : ¬l) :
    c ∧ ¬n := by
  simp [test,«rava»,«moses»] at * <;> grind

end Talmud.CreationOrNearness
