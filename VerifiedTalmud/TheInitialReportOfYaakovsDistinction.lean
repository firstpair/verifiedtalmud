import VerifiedTalmud.Catalog
/-! 61a:12. Use the aligned explanation of Yaakov’s distinction as reported by Rabbi. This reading is amended later on the page. Measure progress by completed presentations. The initial reading restarts oil and preserves progress for blood on the dissenting view. -/
namespace Talmud.TheInitialReportOfYaakovsDistinction
open Catalog

def words : List String := ["תניא", "אמר", "רבי", "לי", "חלק", "ר'", "יעקב", "בלוגין"]

abbrev transmission := («rabbi-yaakov-b-qorshai»,«rabi»)
abbrev resumeAt (oil dissent : Bool) (completed : Nat) := if oil || !dissent then 0 else completed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 5).take 2 = ["ר'", "יעקב"]) else
  false

theorem textualCase (d : Bool) (n : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 0).take 8 = ["תניא", "אמר", "רבי", "לי", "חלק", "ר'", "יעקב", "בלוגין"]) ∧
    (transmission = («rabbi-yaakov-b-qorshai»,«rabi») ∧ resumeAt true d n = 0) := by
  refine ⟨by decide, ?_⟩
  constructor <;> rfl

theorem consequence (n : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 3).take 5 = ["לי", "חלק", "ר'", "יעקב", "בלוגין"]) ∧
    (resumeAt true true n ≠ resumeAt false true n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [resumeAt] <;> omega

end Talmud.TheInitialReportOfYaakovsDistinction
