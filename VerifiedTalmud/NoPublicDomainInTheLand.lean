import VerifiedTalmud.Catalog
/-! 22a:28. The first flag marks the Land of Israel, the second a public domain. He recited the same ruling: in the Land no carrying makes one liable for a public domain. -/
namespace Talmud.NoPublicDomainInTheLand
open Catalog

def words : List String := ["א\"ר", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "ארץ", "ישראל", "אין", "חייבין", "עליה", "משום", "רה\"ר", "יתיב", "רב", "דימי", "וקאמר", "ליה", "להא", "שמעתא", "א\"ל", "אביי", "לרב", "דימי", "מ\"ט"]

abbrev liableForPublicDomain (inTheLand publicDomain : Bool) := !inTheLand && publicDomain

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 1).take 3 = ["יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rav-dimi» then decide ((words.drop 14).take 2 = ["רב", "דימי"]) else
  if p = «abaye» then decide ((words.drop 21).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 6 = ["ארץ", "ישראל", "אין", "חייבין", "עליה", "משום"]) ∧
    (liableForPublicDomain true true = false ∧ liableForPublicDomain false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 7 = ["יתיב", "רב", "דימי", "וקאמר", "ליה", "להא", "שמעתא"]) ∧
    (liableForPublicDomain true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoPublicDomainInTheLand
