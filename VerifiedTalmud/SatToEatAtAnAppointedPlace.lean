import VerifiedTalmud.Catalog
/-! 42b:11–12. First flag: they sat to eat; second: they set a place to eat in advance. Either makes it a joint meal. First flag: they are walking on the road; second: they said “let us eat in such a place”. Only travelers without an appointed place each bless separately. -/
namespace Talmud.SatToEatAtAnAppointedPlace
open Catalog

def paragraph11 : List String := ["היו", "יושבין", "כל", "אחד", "ואחד", "כו':", "הסבו", "אין", "לא", "הסבו", "לא", "ורמינהו", "עשרה", "שהיו", "הולכים", "בדרך", "אע\"פ", "שכולם", "אוכלים", "מככר", "אחד", "כל", "אחד", "ואחד", "מברך", "לעצמו", "ישבו", "לאכול", "אע\"פ", "שכל", "אחד", "ואחד", "אוכל", "מככרו", "אחד", "מברך", "לכולם", "קתני", "ישבו", "אע\"פ", "שלא", "הסבו"]
def paragraph12 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "כגון", "דאמרי", "ניזיל", "וניכול", "לחמא", "בדוך", "פלן"]

def words : List String := paragraph11 ++ paragraph12
abbrev oneBlesses (sat appointedPlace : Bool) : Bool := sat || appointedPlace
abbrev travelersEach (walking appointedPlace : Bool) : Bool := walking && !appointedPlace

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 43).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 26).take 2 = ["ישבו", "לאכול"]) ∧
    (oneBlesses true p = true ∧ oneBlesses false true = true ∧ oneBlesses false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 49).take 5 = ["ניזיל", "וניכול", "לחמא", "בדוך", "פלן"]) ∧
    (travelersEach true false = true ∧ travelersEach w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SatToEatAtAnAppointedPlace
