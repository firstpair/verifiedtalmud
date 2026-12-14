import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 89b:19-21. Rabbi Shimon’s analogy favors a public audience once effective lay status is shared.
MODEL: Compare precedents by audience and status match. Strict dominance requires preserving each existing match and gaining another. The verbal argument supplies effective lay status, the comparison test is a reconstruction.
-/
namespace Talmud.AudienceAnalogyPriority
open Catalog

def test (v : Person) (a b c d : Prop) := v=«shimon-bar-yochai» ∧ (((a → b) ∧ (c → d) ∧ ((b ∧ ¬a) ∨ (d ∧ ¬c))))

theorem criterion (a b : Prop) :
    test «shimon-bar-yochai» a b True True ↔ b ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (c d : Prop) :
    test «shimon-bar-yochai» False True c d ↔ (c → d) := by
  simp [test] at * <;> grind

end Talmud.AudienceAnalogyPriority
