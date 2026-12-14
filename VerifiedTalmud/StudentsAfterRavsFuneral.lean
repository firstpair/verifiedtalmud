import VerifiedTalmud.Catalog
/-! 42b:13–14. The first flag records reclining together, the second a prior agreement to eat in a named place. On the first side only reclining counts. On the second side the agreement is treated like reclining. The students could not decide, and Rav Adda bar Ahava then rose. -/
namespace Talmud.StudentsAfterRavsFuneral
open Catalog

def paragraph13 : List String := ["כי", "נח", "נפשיה", "דרב", "אזלו", "תלמידיו", "בתריה", "כי", "הדרי", "אמרי", "ניזיל", "וניכול", "לחמא", "אנהר", "דנק", "בתר", "דכרכי", "יתבי", "וקא", "מיבעיא", "להו", "הסבו", "דוקא", "תנן", "אבל", "ישבו", "לא", "או", "דילמא", "כיון", "דאמרי", "ניזיל", "וניכול", "ריפתא", "בדוכתא", "פלניתא", "כי", "הסבו", "דמי", "לא", "הוה", "בידייהו"]
def paragraph14 : List String := ["קם", "רב", "אדא", "בר", "אהבה"]

def words : List String := paragraph13 ++ paragraph14
abbrev joined (reclined agreedPlace : Bool) := reclined || agreedPlace

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 44).take 3 = ["אדא", "בר", "אהבה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 21).take 6 = ["הסבו", "דוקא", "תנן", "אבל", "ישבו", "לא"]) ∧
    (joined r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 29).take 10 = ["כיון", "דאמרי", "ניזיל", "וניכול", "ריפתא", "בדוכתא", "פלניתא", "כי", "הסבו", "דמי"]) ∧
    (joined false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.StudentsAfterRavsFuneral
