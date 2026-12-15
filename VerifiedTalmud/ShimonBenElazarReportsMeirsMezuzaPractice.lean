import VerifiedTalmud.Catalog
/-! 31b:10. Expand the two abbreviations as in the aligned objection. Keep the reporter distinct from the scribe. Represent dokhsostos as the inner layer and the shape as a scroll column. This tests the report rather than general validity. -/
namespace Talmud.ShimonBenElazarReportsMeirsMezuzaPractice
open Catalog

def words : List String := ["מיתיבי", "אמר", "רשב\"א", "ר\"מ", "היה", "כותבה", "על", "דוכסוסטוס", "כמין", "דף"]

abbrev report := («rabbi-shimon-b-elazar»,«rabbi-meir»)
inductive Surface where | inner | outer deriving DecidableEq
abbrev fitsReport (s : Surface) (column : Bool) := s == .inner && column

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 1 = ["רשב\"א"]) else
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 8 = ["מיתיבי", "אמר", "רשב\"א", "ר\"מ", "היה", "כותבה", "על", "דוכסוסטוס"]) ∧
    (report.1 = «rabbi-shimon-b-elazar» ∧ report.2 = «rabbi-meir» ∧ report.1 ≠ report.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Surface) (c : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 4 = ["על", "דוכסוסטוס", "כמין", "דף"]) ∧
    (fitsReport s c = true ↔ s = .inner ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.ShimonBenElazarReportsMeirsMezuzaPractice
