import VerifiedTalmud.Catalog
/-! 96a:11. First formulation alone, before the alternative report on 96b. Model the distinction between split and removed. -/
namespace Talmud.PalmLeafQuestion
open Catalog

def report (speaker : Person) (removed valid : Prop) :=
  speaker = «rebbi-mattun» ∧ (removed → ¬ valid)

theorem underdetermination (r : Prop) : report «rebbi-mattun» r True ∧ report «rebbi-mattun» r False ↔ ¬ r := by
  simp [report]

theorem bridge (s r v : Prop) (h : report «rebbi-mattun» r v) (analogy : s → r) : s → ¬ v :=
  fun hs => h.2 (analogy hs)

end Talmud.PalmLeafQuestion
