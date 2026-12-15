import VerifiedTalmud.Catalog
/-! 158b:6. Ben Azzai said it to Rabbi Akiva, telling him “you came” as to an equal. Ben Azzai was a disciple-colleague of Rabbi Akiva, for he spoke to him so; the address does not run the other way. -/
namespace Talmud.BenAzzaiDiscipleAndColleague
open Catalog

def words : List String := ["אמר", "לו", "בן", "עזאי", "על", "החלוקין", "אנו", "מצטערין", "וכו':", "אמר", "ר'", "שמלאי", "עדא", "אמרה", "בן", "עזאי", "תלמיד", "חבר", "דרבי", "עקיבא", "הוה", "דקאמר", "ליה", "שבאת"]

abbrev addressedAsEqual (speaker addressee : Person) : Bool := decide (speaker = «shimon-b-azzai») && decide (addressee = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 2).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-simlai» then decide ((words.drop 11).take 1 = ["שמלאי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 18).take 2 = ["דרבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 4 = ["על", "החלוקין", "אנו", "מצטערין"]) ∧
    (addressedAsEqual «shimon-b-azzai» «rabbi-akiva» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 7 = ["בן", "עזאי", "תלמיד", "חבר", "דרבי", "עקיבא", "הוה"]) ∧
    (addressedAsEqual «rabbi-akiva» «shimon-b-azzai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenAzzaiDiscipleAndColleague
