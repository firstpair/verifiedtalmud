import VerifiedTalmud.Catalog
/-! 54b:15–19. Not seat. She not blood. -/
namespace Talmud.HerNotHerBlood
open Catalog

def paragraph15 : List String := ["אי", "מה", "היא", "עושה", "משכב", "ומושב", "לטמא", "אדם", "ולטמא", "בגדים", "אף", "דמה", "נמי", "עושה", "משכב", "ומושב", "לטמא", "אדם", "ולטמא", "בגדים", "אטו", "דמה", "בר", "משכב", "ומושב", "הוא"]
def paragraph16 : List String := ["ולטעמיך", "אבן", "מנוגעת", "בת", "משכב", "ומושב", "היא", "דאיצטריך", "קרא", "למעוטי", "דתניא", "יכול", "תהא", "אבן", "מנוגעת", "עושה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים"]
def paragraph17 : List String := ["ודין", "הוא", "ומה", "זב", "שאינו", "מטמא", "בביאה", "עושה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים", "אבן", "מנוגעת", "שמטמאה", "בביאה", "אינו", "דין", "שמטמאה", "משכב", "ומושב", "לטמא", "אדם", "לטמא", "בגדים"]
def paragraph18 : List String := ["ת\"ל", "הזב", "הזב", "ולא", "אבן", "מנוגעת", "טעמא", "דמעטיה", "קרא", "הא", "לאו", "הכי", "מטמאה"]
def paragraph19 : List String := ["ומינה", "לאו", "מי", "אמרת", "הזב", "ולא", "אבן", "מנוגעת", "ה\"נ", "אמר", "קרא", "אשר", "היא", "יושבת", "עליו", "היא", "ולא", "דמה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev bloodSeat5018 : Bool := false

theorem textualCase  :
    ((words.drop 20).take 6 = ["אטו", "דמה", "בר", "משכב", "ומושב", "הוא"]) ∧
    (bloodSeat5018 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 103).take 3 = ["היא", "ולא", "דמה"]) ∧
    (bloodSeat5018 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerNotHerBlood
