import VerifiedTalmud.Catalog
/-! 100b:3. Compare the gloss on Rabbi Akiva’s statement with Rav Yosef’s additional example. Only a book identified as Ben Sira outside the first class changes classification. Removing the added case would leave the restriction unchanged on a given book exactly if its identification as Ben Sira already implied membership in the first class. Abaye asks for grounds for the addition. -/
namespace Talmud.YosefAndTheAdditionalBook
open Catalog

def words : List String := ["רבי", "עקיבא", "אומר", "אף", "הקורא", "בספרים", "החיצונים", "וכו':", "תנא", "בספרי", "מינים", "רב", "יוסף", "אמר", "בספר", "בן", "סירא", "נמי", "אסור", "למיקרי", "א\"ל", "אביי", "מאי", "טעמא", "אילימא", "משום", "דכתב", "[ביה]", "לא", "תינטוש", "גילדנא", "מאודניה", "דלא", "ליזיל", "משכיה", "לחבלא", "אלא", "צלי", "יתיה", "בנורא", "ואיכול", "ביה", "תרתין", "גריצים"]

def extended (sectarian sira : Bool) := sectarian || sira

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["רבי", "עקיבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 21).take 1 = ["אביי"]) else
  if p = «ben-sira» then decide ((words.drop 15).take 2 = ["בן", "סירא"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ben-sira» = true ∧
     (words.drop 8).take 3 = ["תנא", "בספרי", "מינים"] ∧
     (words.drop 11).take 9 = ["רב", "יוסף", "אמר", "בספר", "בן", "סירא", "נמי", "אסור", "למיקרי"]) ∧
    (extended s b ≠ s ↔ b = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ben-sira» = true ∧
     (words.drop 20).take 4 = ["א\"ל", "אביי", "מאי", "טעמא"] ∧
     (words.drop 14).take 6 = ["בספר", "בן", "סירא", "נמי", "אסור", "למיקרי"]) ∧
    (extended s b = s ↔ (b = true → s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.YosefAndTheAdditionalBook
