import VerifiedTalmud.Catalog
/-! 37b:13. A true flag means the gored ox is consecrated and the goring ox private. A false flag is the reverse. His first name is abbreviated in this text and the patronymic is written out. -/
namespace Talmud.SacredOxGoring
open Catalog

def words : List String := ["גמ׳", "מתניתין", "דלא", "כר\"ש", "בן", "מנסיא", "דתניא", "שור", "של", "הדיוט", "שנגח", "שור", "של", "הקדש", "ושל", "הקדש", "שנגח", "שור", "של", "הדיוט", "פטור", "שנאמר", "שור", "רעהו", "ולא", "שור", "של", "הקדש", "ר\"ש", "בן", "מנסיא", "אומר", "שור", "של", "הקדש", "שנגח", "שור", "של", "הדיוט", "פטור", "ושל", "הדיוט", "שנגח", "שור", "של", "הקדש", "בין", "תם", "בין", "מועד", "משלם", "נזק", "שלם"]

abbrev firstTanna (_victimSacred : Bool) := false
abbrev menasya (victimSacred : Bool) := victimSacred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 4).take 2 = ["בן", "מנסיא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 7).take 14 = ["שור", "של", "הדיוט", "שנגח", "שור", "של", "הקדש", "ושל", "הקדש", "שנגח", "שור", "של", "הדיוט", "פטור"]) ∧
    (firstTanna v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 40).take 13 = ["ושל", "הדיוט", "שנגח", "שור", "של", "הקדש", "בין", "תם", "בין", "מועד", "משלם", "נזק", "שלם"]) ∧
    (menasya v ≠ firstTanna v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SacredOxGoring
