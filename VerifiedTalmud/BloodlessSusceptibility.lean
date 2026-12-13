import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 33a:9-10. Rabbi Shimon treats slaughter itself as preparing the meat for impurity while the first reading looks to blood.
MODEL: Hold valid slaughter fixed. Separate susceptibility and the ability of an independent source to convey impurity, as required by the question about second-degree hands.
-/
namespace Talmud.BloodlessSusceptibility
open Catalog

def test (v : Person) (_b t : Prop) := v=«shimon-bar-yochai» ∧ (t)

theorem criterion (b t : Prop) :
    (test «shimon-bar-yochai» b t ∧ ¬(b ∧ t)) ↔ ¬b ∧ t := by
  simp [test] at * <;> grind

theorem boundary (b t : Prop) :
    (test «shimon-bar-yochai» b t ↔ b ∧ t) ∧ (test «shimon-bar-yochai» (¬b) t ↔ ¬b ∧ t) ↔ ¬t := by
  simp [test] at * <;> grind

end Talmud.BloodlessSusceptibility
