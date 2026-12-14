import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 87a:1-3. Rabbi Yose son of Rabbi Yehuda rejects wine with surface scum and the inspection seeks the middle third.
MODEL: Idealize three equal bands measured from the top. A draw of positive length must lie wholly within the middle band and independently pass the scum test. This is an inspection model only.
-/
namespace Talmud.LibationThirdInspection
open Catalog

def test (v : Person) (s : Prop) (b x y : Nat) := v=«rabbi-yose-b-yehudah» ∧ (¬s ∧ b≤x ∧ x<y ∧ y≤2*b)

theorem criterion (s : Prop) (b x y : Nat) (h : test «rabbi-yose-b-yehudah» s b x y) :
    y-x≤b ∧ (y-x=b ↔ x=b ∧ y=2*b) := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (b x y z : Nat) (h : test «rabbi-yose-b-yehudah» s b x y) (q : y<z) :
    test «rabbi-yose-b-yehudah» s b y z ↔ z-y≤2*b-y := by
  simp [test] at * <;> grind

end Talmud.LibationThirdInspection
