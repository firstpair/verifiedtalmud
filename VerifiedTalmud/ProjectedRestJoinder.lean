import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 11:1:6. Rabbi Ḥuna answers the joinder question by distinguishing public from private ground below.
MODEL: For two individually short public distances count a four-cubit total only when joining applies. Treat four as outside the exemption.
-/
namespace Talmud.ProjectedRestJoinder
open Catalog

def test (v : Person) (p : Prop) (a b : Nat) := v=«rebbi-huna» ∧ (4≤a ∨ 4≤b ∨ (p ∧ 4≤a+b))

theorem criterion (a b : Nat) :
    test «rebbi-huna» True a b ∧ ¬test «rebbi-huna» False a b ↔ a<4 ∧ b<4 ∧ 4≤a+b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (h : test «rebbi-huna» True a b) (q : ¬test «rebbi-huna» False a b) :
    0<a ∧ 0<b ∧ 4≤a+b ∧ a+b≤6 := by
  simp [test] at * <;> grind

end Talmud.ProjectedRestJoinder
