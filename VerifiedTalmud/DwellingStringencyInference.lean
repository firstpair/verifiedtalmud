import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 37a:13-15. Abaye’s identification of Rabbi Ishmael as the opponent resolves the direction of Rabbi Eliezer’s new-crop ruling.
MODEL: Let the two propositions indicate extension abroad for the new crop. Require a genuine opposition and use Ishmael’s settlement reading as nonextension, keeping the Sabbath argument separate.
-/
namespace Talmud.DwellingStringencyInference
open Catalog

def test (v : Person) (e i : Prop) := v=«abaye» ∧ ((e ↔ ¬i))

theorem criterion (e i : Prop) (h : test «abaye» e i) (q : ¬i) :
    e ∧ ¬test «abaye» False i := by
  simp [test] at * <;> grind

theorem boundary (e i : Prop) (h : test «abaye» e i) :
    test «abaye» (¬e) (¬i) ∧ ¬test «abaye» (¬e) i := by
  simp [test] at * <;> grind

end Talmud.DwellingStringencyInference
