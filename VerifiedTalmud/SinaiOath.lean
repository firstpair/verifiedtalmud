import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 74a:3-4. Rabba bar bar Ḥana fears the oath may concern the Flood. The Sages cite the expression of regret against that reading.
MODEL: Represent the objection as incompatibility between regret and the Flood hypothesis. This is an interpretation of the narrative.
-/
namespace Talmud.SinaiOath
open Catalog

def test (v : Person) (flood regret : Prop) := v=«rabbah-bar-bar-chanah» ∧ (flood → ¬regret)

theorem objection (f r : Prop) (h : test «rabbah-bar-bar-chanah» f r) (k : r) :
    ¬f ∧ ¬test «rabbah-bar-bar-chanah» True r := by
  simp [test] at * <;> grind

theorem underdetermined (r : Prop) :
    (test «rabbah-bar-bar-chanah» True r ∧ test «rabbah-bar-bar-chanah» False r) ↔ ¬r := by
  simp [test] at * <;> grind

end Talmud.SinaiOath
