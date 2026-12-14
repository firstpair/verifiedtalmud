import VerifiedTalmud.Catalog
/-! 110a:8–10. The first flag marks Torah scholars who study, the second that they do so at night. Rav Giddel in the name of Rav reads the verse of a built altar on which Michael offers. Rabbi Yoḥanan reads it of scholars who study the laws of the service. -/
namespace Talmud.ScholarsCreditedWithService
open Catalog

def paragraph8 : List String := ["(תהלים", "קלד,", "א)", "שיר", "המעלות", "הנה", "ברכו", "את", "ה'", "כל", "עבדי", "ה'", "העומדים", "בבית", "ה'", "בלילות", "מאי", "בלילות", "אמר", "ר'", "יוחנן", "אלו", "תלמידי", "חכמים", "העוסקים", "בתורה", "בלילה", "מעלה", "עליהן", "הכתוב", "כאילו", "עסוקים", "בעבודה"]
def paragraph9 : List String := ["(דברי", "הימים", "ב", "ב,", "ג)", "לעולם", "זאת", "על", "ישראל", "אמר", "רב", "גידל", "אמר", "רב", "זה", "מזבח", "בנוי", "ומיכאל", "שר", "הגדול", "עומד", "ומקריב", "עליו", "קרבן"]
def paragraph10 : List String := ["ורבי", "יוחנן", "אמר", "אלו", "תלמידי", "חכמים", "העסוקין", "בהלכות", "עבודה", "מעלה", "עליהם", "הכתוב", "כאילו", "נבנה", "מקדש", "בימיהם"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev countedAsService (studiesTorah atNight : Bool) := studiesTorah && atNight
abbrev countedAsTempleBuilt (scholar studiesServiceLaws : Bool) := scholar && studiesServiceLaws

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 3 = ["יוחנן", "אלו", "תלמידי"]) else
  if p = «rav-giddel» then decide ((words.drop 43).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 44).take 3 = ["גידל", "אמר", "רב"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 6 = ["אלו", "תלמידי", "חכמים", "העוסקים", "בתורה", "בלילה"]) ∧
    (countedAsService true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 63).take 3 = ["העסוקין", "בהלכות", "עבודה"]) ∧
    (countedAsTempleBuilt s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ScholarsCreditedWithService
