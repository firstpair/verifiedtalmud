import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 6a:16-18. Rav Shimi bar Ashi extends Rabbi Shimon’s concern about reputational harm from merit to distant witnesses.
MODEL: Test the credibility of a proposed adverse explanation under either exception. Treat both as proposed grounds only, without judging individuals.
-/
namespace Talmud.ReputationalObjection
open Catalog

def test (v z : Person) (g m w : Prop) := v=«rav-shimi-b-ashi» ∧ z=«shimon-bar-yochai» ∧ (¬(g ∧ (m ∨ w)))

theorem criterion (m w : Prop) :
    test «rav-shimi-b-ashi» «shimon-bar-yochai» False m w ∧ ¬test «rav-shimi-b-ashi» «shimon-bar-yochai» True m w ↔ m ∨ w := by
  simp [test,«rav-shimi-b-ashi»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (g m w : Prop) :
    test «rav-shimi-b-ashi» «shimon-bar-yochai» g False w ∧ test «rav-shimi-b-ashi» «shimon-bar-yochai» g m False ∧ g ↔ g ∧ ¬m ∧ ¬w := by
  simp [test,«rav-shimi-b-ashi»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ReputationalObjection
