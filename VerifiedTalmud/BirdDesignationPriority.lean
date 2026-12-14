import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 28a:9-10. Rav Shimi bar Ashi explains Rav Hisda’s two designation points.
MODEL: Record whether the owner assigned a role at purchase, whether the priest chooses at performance and whether the priest’s later choice controls. Earlier designation preempts the later route.
-/
namespace Talmud.BirdDesignationPriority
open Catalog

def test (v w : Person) (o p r : Prop) := v=«rav-chisda» ∧ w=«rav-shimi-b-ashi» ∧ ((r ↔ ¬o ∧ p))

theorem criterion (o p : Prop) :
    test «rav-chisda» «rav-shimi-b-ashi» o p True ∧ ¬test «rav-chisda» «rav-shimi-b-ashi» (¬o) p True ↔ ¬o ∧ p := by
  simp [test,«rav-chisda»,«rav-shimi-b-ashi»] at * <;> grind

theorem boundary (o p : Prop) :
    (test «rav-chisda» «rav-shimi-b-ashi» o p False ↔ test «rav-chisda» «rav-shimi-b-ashi» o (¬p) False) ↔ o := by
  simp [test,«rav-chisda»,«rav-shimi-b-ashi»] at * <;> grind

end Talmud.BirdDesignationPriority
