import VerifiedTalmud.Catalog
/-! 11b:7. Each flag denotes a region supporting intercalation. Compare the outcome with and without Judea. The additional reason for rejoicing is distinct from the two-region requirement. -/
namespace Talmud.TheThreeRegionsAndTheOmer
open Catalog

def words : List String := ["ת\"ר", "על", "שלשה", "ארצות", "מעברין", "את", "השנה", "יהודה", "ועבר", "הירדן", "והגליל", "על", "שתים", "מהן", "מעברין", "ועל", "אחת", "מהן", "אין", "מעברין", "ובזמן", "שיהודה", "אחת", "מהן", "הכל", "שמחין", "שאין", "עומר", "בא", "אלא", "מיהודה"]

abbrev count63 (a b c : Bool) := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)
abbrev qualifies63 (j t g : Bool) := 2 ≤ count63 j t g

theorem textualCase (t g : Bool) :
    ((words.drop 7).take 13 = ["יהודה", "ועבר", "הירדן", "והגליל", "על", "שתים", "מהן", "מעברין", "ועל", "אחת", "מהן", "אין", "מעברין"]) ∧
    ((qualifies63 true t g ∧ ¬ qualifies63 false t g) ↔ t ≠ g) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

theorem consequence (t g : Bool) :
    ((words.drop 20).take 11 = ["ובזמן", "שיהודה", "אחת", "מהן", "הכל", "שמחין", "שאין", "עומר", "בא", "אלא", "מיהודה"]) ∧
    (qualifies63 false t g ↔ t = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

end Talmud.TheThreeRegionsAndTheOmer
