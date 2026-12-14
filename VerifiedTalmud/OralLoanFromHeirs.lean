import VerifiedTalmud.Catalog
/-! 6b:15–16. The flag is the principle that an oral loan is collected from heirs. Rabbi Yosei accepts it and the first tanna rejects it. The dispute is placed in the case where he caused damage. -/
namespace Talmud.OralLoanFromHeirs
open Catalog

def paragraph15 : List String := ["אלא", "בנודר", "ומעריך", "ומקדיש", "כ\"ע", "לא", "פליגי", "כי", "פליגי", "באם", "הזיק", "תנא", "קמא", "סבר", "אם", "הזיק", "אינו", "חייב", "בתשלומין", "ורבי", "יוסי", "סבר", "אם", "הזיק", "חייב", "בתשלומין"]
def paragraph16 : List String := ["במאי", "קמיפלגי", "אמר", "רב", "יוסף", "במלוה", "על", "פה", "גובה", "מן", "היורשין", "קמיפלגי", "תנא", "קמא", "סבר", "מלוה", "על", "פה", "אינו", "גובה", "מן", "היורשין", "ורבי", "יוסי", "סבר", "המלוה", "על", "פה", "גובה", "מן", "היורשין"]

def words : List String := paragraph15 ++ paragraph16
abbrev heirsPay (oralLoanCollects : Bool) := oralLoanCollects

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 1 = ["יוסף"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 1 = ["יוסי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 38).take 19 = ["תנא", "קמא", "סבר", "מלוה", "על", "פה", "אינו", "גובה", "מן", "היורשין", "ורבי", "יוסי", "סבר", "המלוה", "על", "פה", "גובה", "מן", "היורשין"]) ∧
    (heirsPay true = true ∧ heirsPay false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 4 = ["כי", "פליגי", "באם", "הזיק"]) ∧
    (heirsPay a ≠ heirsPay b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OralLoanFromHeirs
