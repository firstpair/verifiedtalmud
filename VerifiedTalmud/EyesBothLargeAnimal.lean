import VerifiedTalmud.Catalog
/-! 3b:6–7. The flag says whether a person; blemish. Not a blemish. -/
namespace Talmud.EyesBothLargeAnimal
open Catalog

def paragraph6 : List String := ["לא", "משום", "דהוה", "ליה", "שרוע", "הכי", "נמי", "מסתברא", "דתנן", "מומין", "אלו", "בין", "קבועין", "בין", "עוברין", "פוסלין", "יתר", "עליהן", "אדם", "עיניו", "שתיהן", "גדולות", "שתיהן", "קטנות"]
def paragraph7 : List String := ["גבי", "אדם", "הוא", "דכתיב", "(ויקרא", "כב,", "ד)", "איש", "איש", "מזרע", "אהרן", "דבעינן", "איש", "שוה", "בזרעו", "של", "אהרן", "אבל", "בהמה", "שתיהן", "גדולות", "שתיהן", "קטנות", "נמי", "לא", "הוי", "מומא"]

def words : List String := paragraph6 ++ paragraph7
abbrev blemish4338 (person : Bool) : Bool := person

theorem textualCase  :
    ((words.drop 18).take 6 = ["אדם", "עיניו", "שתיהן", "גדולות", "שתיהן", "קטנות"]) ∧
    (blemish4338 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 10 = ["אבל", "בהמה", "שתיהן", "גדולות", "שתיהן", "קטנות", "נמי", "לא", "הוי", "מומא"]) ∧
    (blemish4338 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EyesBothLargeAnimal
