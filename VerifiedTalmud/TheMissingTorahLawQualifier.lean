import VerifiedTalmud.Catalog
/-! 4a:1. The opening validity clause has no such qualifier. The proposed wording for Meir supplies it after his name. The question expects the explicit qualifier if the ruling is restricted to Torah law. This formalizes the wording objection alone. -/
namespace Talmud.TheMissingTorahLawQualifier
open Catalog

def words : List String := ["וחתמו", "ונתנו", "לה", "כשר", "וכ\"ת", "אנן", "מדאורייתא", "קא", "מתנינן", "לה", "אי", "הכי", "אומר", "היה", "ר\"מ", "דבר", "תורה", "מיבעי", "ליה"]

abbrev expected (torahOnly : Bool) := if torahOnly then ["דבר","תורה"] else []

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["וחתמו", "ונתנו", "לה", "כשר"] ∧
     (words.drop 12).take 7 = ["אומר", "היה", "ר\"מ", "דבר", "תורה", "מיבעי", "ליה"]) ∧
    ((words.take 4).contains "תורה" = false ∧ (words.drop 15).take 2 = expected true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 6 = ["וכ\"ת", "אנן", "מדאורייתא", "קא", "מתנינן", "לה"] ∧
     (words.drop 10).take 2 = ["אי", "הכי"]) ∧
    ((expected t ≠ []) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheMissingTorahLawQualifier
