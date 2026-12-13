import VerifiedTalmud.ExteriorSixth

/-!
SOURCE: Bava Batra 90b:2. Pappa bar Shmuel distinguishes a new unit from enlargement of an old one.
MODEL: Use the English comparative volumes two and three log. Passing this test does not imply acceptance by a town.
-/
namespace Talmud.NewKefizaMeasure
open Catalog

def escapes (v : Person) (fresh : Prop) (n k : Nat) :=
  (v=«rav-pappa-b-shmuel» ∧ fresh) ∨ ExteriorSixth.allowed «shmuel-(amora)» n k

theorem distinguish (f : Prop) (u : Nat) (h : u>0) :
    escapes «rav-pappa-b-shmuel» f (2*u) u ↔ f := by
  rw [escapes,ExteriorSixth.equivalent]; simp; omega

theorem minimum (n : Nat) :
    escapes «rav-pappa-b-shmuel» False n 1 ↔ 5≤n := by
  rw [escapes,ExteriorSixth.equivalent]; simp

end Talmud.NewKefizaMeasure
