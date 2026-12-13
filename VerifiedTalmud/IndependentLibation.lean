import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 104a:10-14. Rav Ashi compares two and five log. The response distinguishes four plus one reserved for a communal gift.
MODEL: Test the arithmetic obstruction to exhausting a quantity in complete standard portions of three, four or six. This does not decide when division is permitted.
-/
namespace Talmud.IndependentLibation
open Catalog

def test (v : Person) (total : Nat) := v=«rav-ashi» ∧ ∃ a b c : Nat, 3*a+4*b+6*c=total

theorem impossibility (t : Nat) (h : 0<t) (k : t<6) :
    ¬test «rav-ashi» t ↔ t=1 ∨ t=2 ∨ t=5 := by
  constructor
  · intro p; have x:=show test «rav-ashi» 3 from ⟨rfl,1,0,0,rfl⟩; have y:=show test «rav-ashi» 4 from ⟨rfl,0,1,0,rfl⟩; grind
  · rintro q ⟨_,a,b,c,e⟩; omega

theorem tail (t : Nat) (h : 6≤t) :
    test «rav-ashi» t := by
  refine ⟨rfl,(t-4*(t%3))/3,t%3,0,?_⟩; omega

theorem residue (k : Nat) (h : k<5) :
    test «rav-ashi» (5-k) ↔ k=1 ∨ k=2 := by
  have p:=impossibility (5-k) (by omega) (by omega)
  grind

end Talmud.IndependentLibation
