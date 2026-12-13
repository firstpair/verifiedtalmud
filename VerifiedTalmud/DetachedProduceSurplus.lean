import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 84a:18. Rabbi Akiva’s allocation to heirs extends beyond the surplus borrowed from Rabbi Tarfon’s wording.
MODEL: For total t and claim c compare heir shares h under the whole-property interpretation and a hypothetical surplus-only reading. The latter is not assigned as Rabbi Tarfon’s entire view.
-/
namespace Talmud.DetachedProduceSurplus
open Catalog

def test (v : Person) (b : Prop) (t c h : Nat) := v=«rabbi-akiva» ∧ ((b ∧ h=t) ∨ (¬b ∧ h=t-c))

theorem criterion (t c h : Nat) (q : test «rabbi-akiva» True t c h) :
    test «rabbi-akiva» False t c h ↔ c=0 ∨ t=0 := by
  simp [test] at * <;> omega

theorem boundary (t c x y : Nat) (q : test «rabbi-akiva» True t c x) (h : test «rabbi-akiva» False t c y) :
    x-y=min t c ∧ y≤x := by
  simp [test] at * <;> omega

end Talmud.DetachedProduceSurplus
