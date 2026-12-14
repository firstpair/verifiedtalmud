import VerifiedTalmud.Catalog
/-! 25b:8–9. The first flag selects Rabbi Yehuda HaNasi’s view; the second marks testimony that lets the son eat teruma rather than marry as a priest. Rabbi Ḥiyya demands one answer for both; the Gemara concludes that he did not elevate a son on his father’s word. -/
namespace Talmud.FatherVouchesForPriestlySon
open Catalog

def paragraph8 : List String := ["תסתיים", "דר'", "העלה", "בן", "ע\"פ", "אביו", "לכהונה", "דתניא", "הרי", "שבא", "ואמר", "בני", "זה", "וכהן", "הוא", "נאמן", "להאכילו", "בתרומה", "ואינו", "נאמן", "להשיאו", "אשה", "דברי", "רבי", "אמר", "לו", "ר'", "חייא", "אם", "אתה", "מאמינו", "להאכילו", "בתרומה", "תאמינו", "להשיאו", "אשה", "ואם", "אי", "אתה", "מאמינו", "להשיאו", "אשה", "לא", "תאמינו", "לאכול", "בתרומה"]
def paragraph9 : List String := ["א\"ל", "אני", "מאמינו", "להאכילו", "בתרומה", "שבידו", "להאכילו", "בתרומה", "ואיני", "מאמינו", "להשיאו", "אשה", "שאין", "בידו", "להשיאו", "אשה", "תסתיים", "ומדרבי", "העלה", "בן", "ע\"פ", "אביו", "לכהונה", "ר'", "חייא", "העלה", "אח", "ע\"פ", "אחיו", "ללויה"]

def words : List String := paragraph8 ++ paragraph9
abbrev credible (rabbiView forTeruma : Bool) : Bool := rabbiView && forTeruma

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 23).take 1 = ["רבי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 27).take 1 = ["חייא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 7 = ["נאמן", "להאכילו", "בתרומה", "ואינו", "נאמן", "להשיאו", "אשה"]) ∧
    (credible true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 70).take 3 = ["חייא", "העלה", "אח"]) ∧
    (credible h true = credible h false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.FatherVouchesForPriestlySon
