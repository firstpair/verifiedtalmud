import VerifiedTalmud.Catalog
/-! 100b:6. The claim concerns wheat and the admission barley. Hold the other conditions of a partial admission fixed. His position removes the same-kind requirement, answering the objection about two distinct slaves. -/
namespace Talmud.WheatAndBarleyAdmission
open Catalog

def words : List String := ["ואכתי", "מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו", "לא", "טענו", "סבר", "לה", "כר\"ג", "דתנן", "טענו", "חטים", "והודה", "שעורים", "פטור", "ר\"ג", "מחייב"]

abbrev oath105 (gamliel sameKind : Bool) := sameKind || gamliel

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 20).take 1 = ["ר\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 15).take 5 = ["טענו", "חטים", "והודה", "שעורים", "פטור"]) ∧
    (oath105 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 20).take 2 = ["ר\"ג", "מחייב"]) ∧
    (oath105 g false = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WheatAndBarleyAdmission
