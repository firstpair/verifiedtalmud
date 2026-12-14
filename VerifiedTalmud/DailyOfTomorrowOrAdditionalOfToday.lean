import VerifiedTalmud.Catalog
/-! 49a:20–22. Today’s daily offering is both more frequent and of sanctified day, so it clearly comes first. Rabbi Ḥiyya bar Avin is the catalog’s Rav Ḥiyya bar Avin. Tomorrow’s daily offering is more frequent, but today’s additional offering belongs to the sanctified day, so neither consideration decides. -/
namespace Talmud.DailyOfTomorrowOrAdditionalOfToday
open Catalog

def paragraph20 : List String := ["גמ׳", "בעא", "מיניה", "ר'", "חייא", "בר", "אבין", "מרב", "חסדא", "ציבור", "שאין", "להן", "תמידין", "ומוספין", "אי", "זה", "מהן", "קודם"]
def paragraph21 : List String := ["היכי", "דמי", "אילימא", "תמידין", "דיומיה", "ומוספין", "דיומיה", "פשיטא", "תמידין", "עדיפי", "דהוו", "להו", "תדיר", "ומקודש"]
def paragraph22 : List String := ["אלא", "תמידין", "דלמחר", "ומוספין", "דהאידנא", "תמידין", "עדיפי", "שכן", "תדיר", "או", "דלמא", "מוספין", "עדיפי", "דהוו", "להו", "מקודש"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev clearPriority (tamidFrequent tamidSanctified : Bool) : Bool := tamidFrequent && tamidSanctified

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 3).take 4 = ["ר'", "חייא", "בר", "אבין"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["מרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 26).take 6 = ["תמידין", "עדיפי", "דהוו", "להו", "תדיר", "ומקודש"]) ∧
    (clearPriority true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 37).take 11 = ["תמידין", "עדיפי", "שכן", "תדיר", "או", "דלמא", "מוספין", "עדיפי", "דהוו", "להו", "מקודש"]) ∧
    (clearPriority true false = false ∧ clearPriority false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DailyOfTomorrowOrAdditionalOfToday
