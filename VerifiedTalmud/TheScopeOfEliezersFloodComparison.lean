import VerifiedTalmud.Catalog
/-! 13a:21. Model the two actions stated in the objection. The flood is a comparison. Compare the two predicates without deciding the ensuing answer to the objection. -/
namespace Talmud.TheScopeOfEliezersFloodComparison
open Catalog

def words : List String := ["היכי", "עביד", "הכי", "והתניא", "ר\"א", "אומר", "כל", "האוחז", "באמתו", "ומשתין", "כאילו", "מביא", "מבול", "לעולם"]

abbrev covered (holding urinating : Bool) := holding && urinating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["ר\"א"]) else
  false

theorem textualCase (h u : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 6 = ["ר\"א", "אומר", "כל", "האוחז", "באמתו", "ומשתין"] ∧
     (words.drop 10).take 4 = ["כאילו", "מביא", "מבול", "לעולם"]) ∧
    (covered h u = true ↔ h = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases u <;> decide

theorem consequence (h u : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 4 = ["כל", "האוחז", "באמתו", "ומשתין"]) ∧
    (h ≠ covered h u ↔ h = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases u <;> decide

end Talmud.TheScopeOfEliezersFloodComparison
