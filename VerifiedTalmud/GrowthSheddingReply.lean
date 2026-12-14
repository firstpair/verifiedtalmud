import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 59a:6. Rabbi Hiyya answers Rav’s continued-growth concern by pointing to shedding.
MODEL: Test the logical premise of necessary accumulation in a stylized period with growth and losses bounded by available stock. No biological rate is claimed.
-/
namespace Talmud.GrowthSheddingReply
open Catalog

def test (v w : Person) (x g s y : Nat) := v=«rav» ∧ w=«rabbi-chiyya» ∧ (s≤x+g ∧ y+s=x+g)

theorem criterion (x g s y : Nat) (h : test «rav» «rabbi-chiyya» x g s y) :
    x<y ↔ s<g := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

theorem boundary (x g s y z : Nat) (h : test «rav» «rabbi-chiyya» x g s y) (k : test «rav» «rabbi-chiyya» y s g z) :
    z=x ∧ (y>z ↔ s<g) := by
  simp [test,«rav»,«rabbi-chiyya»] at * <;> grind

end Talmud.GrowthSheddingReply
