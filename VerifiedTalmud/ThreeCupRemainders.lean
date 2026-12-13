import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:4:12. Rabbi Zeira requires all three cups while Rabbi Hila requires only the one used for sprinkling.
MODEL: Track volumes remaining in the used cup and the other two. Equality of poured volume does not identify the required set of cups.
-/
namespace Talmud.ThreeCupRemainders
open Catalog

def test (v : Person) (u a b x : Nat) := v=«rav-zera» ∧ x=u+a+b ∨ v=«rabbi-ila-jerusalem» ∧ x=u

theorem criterion (u a b x y : Nat) (q : test «rav-zera» u a b x) (h : test «rabbi-ila-jerusalem» u a b y) :
    x-y=a+b ∧ (x=y ↔ a=0 ∧ b=0) := by
  simp [test,«rav-zera»,«rabbi-ila-jerusalem»] at * <;> grind

theorem boundary (u a b x : Nat) (p : test «rav-zera» u a b x) :
    test «rabbi-ila-jerusalem» a u b x ↔ u=0 ∧ b=0 := by
  simp [test,«rav-zera»,«rabbi-ila-jerusalem»] at * <;> grind

end Talmud.ThreeCupRemainders
