import VerifiedTalmud.Catalog
/-! 65a:1–2. The first flag records that the owner owes him money, the second that he benefits from the slave. Without a debt it is no interest. It looks like interest, as Rav Yosef bar Minyumi says in Rav Naḥman’s name of a lender who lives in the borrower’s courtyard. -/
namespace Talmud.LenderLivingInTheCourtyard
open Catalog

def paragraph1 : List String := ["דניחא", "ליה", "דלא", "נסתרי", "עבדיה"]
def paragraph2 : List String := ["אמר", "ליה", "הני", "מילי", "היכא", "דלא", "מסיק", "ביה", "זוזי", "מר", "כיון", "דמסיק", "בהו", "זוזי", "מיחזי", "כרבית", "דאמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "אע\"פ", "שאמרו", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "אינו", "צריך", "להעלות", "לו", "שכר", "הלוהו", "ודר", "בחצירו", "צריך", "להעלות", "לו", "שכר", "אמר", "ליה", "הדרי", "בי"]

def words : List String := paragraph1 ++ paragraph2
abbrev looksLikeInterest (owedMoney benefitTaken : Bool) := owedMoney && benefitTaken

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 23).take 3 = ["יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 26).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 7 = ["הני", "מילי", "היכא", "דלא", "מסיק", "ביה", "זוזי"]) ∧
    (looksLikeInterest false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 41).take 7 = ["הלוהו", "ודר", "בחצירו", "צריך", "להעלות", "לו", "שכר"]) ∧
    (looksLikeInterest true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LenderLivingInTheCourtyard
