import VerifiedTalmud.Catalog
/-! 20b:11–13. The first flag says the reciter’s obligation is by Torah law; the second that the listener’s is. One who is not obligated cannot discharge others. If a wife can discharge her husband’s Torah obligation, her own obligation must be by Torah law. The Gemara goes on to reject the proof by reading the case as a husband who ate only a rabbinic measure. -/
namespace Talmud.WomenAndGraceAfterMeals
open Catalog

def paragraph11 : List String := ["א\"ל", "רבינא", "לרבא", "נשים", "בברכת", "המזון", "דאורייתא", "או", "דרבנן", "למאי", "נפקא", "מינה", "לאפוקי", "רבים", "ידי", "חובתן", "אי", "אמרת", "(בשלמא)", "דאורייתא", "אתי", "דאורייתא", "ומפיק", "דאורייתא", "(אלא", "אי)", "אמרת", "דרבנן", "הוי", "שאינו", "מחוייב", "בדבר", "וכל", "שאינו", "מחוייב", "בדבר", "אינו", "מוציא", "את", "הרבים", "ידי", "חובתן", "מאי"]
def paragraph12 : List String := ["ת\"ש", "באמת", "אמרו", "בן", "מברך", "לאביו", "ועבד", "מברך", "לרבו", "ואשה", "מברכת", "לבעלה", "אבל", "אמרו", "חכמים", "תבא", "מארה", "לאדם", "שאשתו", "ובניו", "מברכין", "לו"]
def paragraph13 : List String := ["אי", "אמרת", "בשלמא", "דאורייתא", "אתי", "דאורייתא", "ומפיק", "דאורייתא", "אלא", "אי", "אמרת", "דרבנן", "אתי", "דרבנן", "ומפיק", "דאורייתא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev canDischarge (reciterByTorah listenerByTorah : Bool) := reciterByTorah || !listenerByTorah

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 2 = ["רבינא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 1).take 3 = ["רבינא", "לרבא", "נשים"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 10 = ["וכל", "שאינו", "מחוייב", "בדבר", "אינו", "מוציא", "את", "הרבים", "ידי", "חובתן"]) ∧
    (canDischarge true l = true ∧ canDischarge false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 3 = ["ואשה", "מברכת", "לבעלה"]) ∧
    (canDischarge w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WomenAndGraceAfterMeals
