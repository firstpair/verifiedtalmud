import VerifiedTalmud.Catalog
/-! 58a:9. Birds on the baskets become burnt offerings. Distinguish mere accompaniment from an offering required as part of the rite in Rav Amram’s explanation. The birds decorate the first fruits. In the modeled distinction lack of an integral connection defeats the inference even if both are brought together. -/
namespace Talmud.BirdsAsBasketAdornment
open Catalog

def words : List String := ["א\"ה", "בכורים", "נמי", "דתנן", "הגוזלות", "שעל", "גבי", "הסלין", "היו", "עולות", "והסלים", "שבידם", "ניתנין", "לכהנים", "הנהו", "לעטר", "בכורים", "הוא", "דאתו"]

def context58ap8 : List String := ["שאור", "דהותר", "מכללו", "במקדש", "מאי", "ניהו", "לאו", "שתי", "הלחם", "דקרבה", "נדבה", "אמר", "רב", "עמרם", "לא", "ליקרב", "עמהם"]
def qualifies (offeredTogether integral : Bool) := offeredTogether && integral
def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((context58ap8.drop 11).take 3 = ["אמר", "רב", "עמרם"]) else
  false

theorem textualCase  :
    (inPassage «rav-amram» = true ∧
     (words.drop 4).take 6 = ["הגוזלות", "שעל", "גבי", "הסלין", "היו", "עולות"] ∧
     (words.drop 10).take 4 = ["והסלים", "שבידם", "ניתנין", "לכהנים"]) ∧
    (qualifies true true = true ∧ qualifies true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (brought : Bool) :
    (inPassage «rav-amram» = true ∧
     (words.drop 14).take 5 = ["הנהו", "לעטר", "בכורים", "הוא", "דאתו"]) ∧
    (qualifies brought false = false) := by
  refine ⟨by decide, ?_⟩
  cases brought <;> decide

end Talmud.BirdsAsBasketAdornment
