import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 141b:21-25. Rava’s purse liability is reconciled with Rabbi Nathan’s self-carrying rule and the bed analogy.
MODEL: For a living person, no separate personal charge. The accompanying object is exempt if subordinate. Distinguish a necessary bed from an independent purse.
-/
namespace Talmud.IndependentPurseCharge
open Catalog

def test (v w : Person) (s p x : Prop) := v=«rava» ∧ w=«rabbi-natan-habavli» ∧ (¬p ∧ (x ↔ ¬s))

theorem criterion (p x : Prop) :
    test «rava» «rabbi-natan-habavli» False p x ∧ ¬test «rava» «rabbi-natan-habavli» True p x ↔ ¬p ∧ x := by
  simp [test,«rava»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (s p x : Prop) (h : test «rava» «rabbi-natan-habavli» s p x) :
    test «rava» «rabbi-natan-habavli» (¬s) p (¬x) ∧ ¬test «rava» «rabbi-natan-habavli» (¬s) (¬p) x := by
  simp [test,«rava»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.IndependentPurseCharge
