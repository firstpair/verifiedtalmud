import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 136a:27. Rabbi Akiva differs from the sages on the increment after a Syrian crop has reached one third.
MODEL: Normalize completed growth to three equal units of size u. Compare amounts subject to separation, assuming the post-purchase increment equals the remaining growth.
-/
namespace Talmud.SyrianGrowthThird
open Catalog

def test (v : Person) (r : Prop) (u x y : Nat) := v=«rabbi-akiva» ∧ (0<u ∧ x≤3*u ∧ (x<u ∧ y=3*u ∨ u≤x ∧ (r ∧ y=3*u-x ∨ ¬r ∧ y=0)))

theorem criterion (u x a b : Nat) (q : test «rabbi-akiva» True u x a) (h : test «rabbi-akiva» False u x b) :
    a>b ↔ u≤x ∧ x<3*u := by
  simp [test] at * <;> grind

theorem boundary (u x y : Nat) (q : test «rabbi-akiva» True u x y) (h : u≤x) :
    x+y=3*u ∧ y≤2*u := by
  simp [test] at * <;> grind

end Talmud.SyrianGrowthThird
