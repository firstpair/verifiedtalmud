import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:8:2. Samuel son of Rav Isaac responds to the curdling proposal with the concern about material remaining in the gaps.
MODEL: Evaluate the textual objection only, without a claim about physical safety. Distinguish removal of visible material from exclusion of all residue.
-/
namespace Talmud.MilkResidualConcern
open Catalog

def test (v : Person) (exposure visible gaps : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ exposure ∧ (visible ∨ gaps)

theorem criterion (e g : Prop) :
    test «rabbi-shmuel-b-yitzhak» e False g ∧ ¬test «rabbi-shmuel-b-yitzhak» e False False ↔ e ∧ g := by
  simp [test] at * <;> grind

theorem boundary (e v : Prop) :
    (test «rabbi-shmuel-b-yitzhak» e v False ↔ test «rabbi-shmuel-b-yitzhak» e v True) ↔ ¬e ∨ v := by
  simp [test] at * <;> grind

end Talmud.MilkResidualConcern
