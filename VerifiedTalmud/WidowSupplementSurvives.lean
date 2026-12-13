import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 104b:4. Rabbi Joshua ben Levi reports Bar Kappara’s distinction between the statutory principal and the additional settlement.
MODEL: Assume waiver of the principal in the stated circumstance and no independent defense to the supplement. Use dinars throughout.
-/
namespace Talmud.WidowSupplementSurvives
open Catalog

def test (v w : Person) (p t r : Nat) := v=«rabbi-yehoshua-b-levi» ∧ w=«bar-kappara» ∧ ((p=100 ∨ p=200) ∧ p+r=t)

theorem criterion (p t r : Nat) (h : test «rabbi-yehoshua-b-levi» «bar-kappara» p t r) :
    t-r=p ∧ (r=0 ↔ t=p) := by
  simp [test,«rabbi-yehoshua-b-levi»,«bar-kappara»] at * <;> grind

theorem boundary (t x z : Nat) (q : test «rabbi-yehoshua-b-levi» «bar-kappara» 100 t x) :
    test «rabbi-yehoshua-b-levi» «bar-kappara» 200 t z ↔ x=z+100 := by
  simp [test,«rabbi-yehoshua-b-levi»,«bar-kappara»] at * <;> grind

end Talmud.WidowSupplementSurvives
