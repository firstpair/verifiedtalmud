import VerifiedTalmud.Catalog
/-! 51a:17–19. Vary whether the griddle comparison already establishes oil. Separate the basic requirement from any increase. Use the aligned identification as the son of Rabbi Yoḥanan ben Beroka. Count only the attempted analogy and the additional verse as routes to the amount. -/
namespace Talmud.EstablishingOilAndAddingOil
open Catalog

def paragraph17 : List String := ["והכי", "קאמר", "בשמן", "להוסיף", "לה", "שמן", "דאי", "לקבוע", "שמן", "לא", "צריך", "כיון", "דכתיב", "בה", "(ויקרא", "ו,", "יד)", "על", "מחבת", "כמנחת", "מחבת", "דמיא"]
def paragraph18 : List String := ["או", "אינו", "אלא", "לקבוע", "לה", "שמן", "דאי", "לא", "כתב", "רחמנא", "בשמן", "ה\"א", "תיהוי", "כמנחת", "חוטא"]
def paragraph19 : List String := ["הדר", "אמר", "תיהוי", "נמי", "לקבוע", "לה", "שמן", "תיתי", "מדינא", "ודן", "דינא", "ולא", "אתיא", "ליה", "ואצרכא", "קרא", "סולת", "מנחה", "תמיד", "כדמסיים", "רבי", "ישמעאל", "מילתיה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev baseline (griddle phrase : Bool) := griddle || phrase
abbrev establishesAmount (analogy furtherText : Bool) := analogy || furtherText

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 57).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 2).take 4 = ["בשמן", "להוסיף", "לה", "שמן"] ∧
     (words.drop 22).take 6 = ["או", "אינו", "אלא", "לקבוע", "לה", "שמן"]) ∧
    (baseline g true ≠ baseline g false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (text : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 46).take 5 = ["ודן", "דינא", "ולא", "אתיא", "ליה"] ∧
     (words.drop 51).take 9 = ["ואצרכא", "קרא", "סולת", "מנחה", "תמיד", "כדמסיים", "רבי", "ישמעאל", "מילתיה"]) ∧
    (establishesAmount false text = true ↔ text = true) := by
  refine ⟨by decide, ?_⟩
  cases text <;> decide

end Talmud.EstablishingOilAndAddingOil
