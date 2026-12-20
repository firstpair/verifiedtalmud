import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:1–2, 35b:3, 35b:6, 35b:7, 35b:8. Model the exchange between Rava and Rav Yehuda of Diskarta. Compare inclusion in the general word with inclusion after imposing likeness to the final items. For the cited second tithe illustration test the two stated features together, descent from produce and growth sustained by the ground. This records the illustration before comparing the forms. A new case must be similar and outside the original list to enlarge its extension. Treat the broad heading as admitting the candidate. Compare that with a demand for resemblance on two points as explained in the continuation. One matching aspect suffices with two generalizations, while two are required with two details. Find precisely the candidates admitted by the former alone. -/
namespace Talmud.TheEffectOfTheClosingTerm
open Catalog

def paragraph1 : List String := ["חיה", "בכלל", "בהמה"]
def paragraph2 : List String := ["א\"ל", "חיה", "בכלל", "בהמה", "הא", "כתיב", "בקר", "וצאן", "והוה", "ליה", "פרט", "וכלל", "ואי", "אתה", "דן", "אלא", "כעין", "הפרט"]
def paragraph3 : List String := ["ומנלן", "דהכי", "הוא", "דתניא"]
def paragraph6 : List String := ["מכדי", "כלל", "ופרט", "וכלל", "כעין", "פרטא", "דיינינן", "כללא", "בתרא", "מאי", "אהני", "אהני", "לאוסופי", "כל", "דדמי", "ליה"]
def paragraph7 : List String := ["ותו", "פרט", "וכלל", "ופרט", "כעין", "הפרט", "דיינינן", "פרטא", "בתראה", "מאי", "אהני", "אי", "לאו", "פרטא", "בתראה", "ה\"א", "נעשה", "כלל", "מוסף", "על", "הפרט"]
def paragraph8 : List String := ["ומכדי", "תרין", "כללי", "ופרטא", "ותרין", "פרטי", "וכללא", "(כללא)", "כעין", "פרטא", "דיינינן", "מאי", "איכא", "ביני", "וביני"]
def context35ap8 : List String := ["אמר", "ליה", "רב", "יהודה", "מדיסקרתא", "לרבא", "ולילף", "מן", "הדין", "קרא", "(ויקרא", "א,", "ב)", "מן", "פרט", "הבהמה", "כלל", "בקר", "וצאן", "חזר", "ופרט", "פרט", "וכלל", "ופרט", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]
def context35ap9 : List String := ["א\"ל", "מן", "האי", "ליכא", "למשמע", "מינה", "דאי", "מהתם", "הוה", "אמינא", "הבהמה"]
def context35bp4 : List String := ["(דברים", "יד,", "כו)", "ונתת", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "כלל", "בבקר", "ובצאן", "וביין", "ובשכר", "פרט", "ובכל", "אשר", "תשאלך", "נפשך", "חזר", "וכלל"]
def context35bp5 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "פרי", "מפרי", "וגידולי", "קרקע", "אף", "כל", "פרי", "מפרי", "וגידולי", "קרקע"]
def context35bp9 : List String := ["איכא", "דאילו", "תרתין", "כללי", "ופרטא", "אי", "איכא", "פרטא", "דדמי", "ליה", "אפילו", "בחד", "צד", "מרבינן", "תרי", "פרטי", "וכללא", "אי", "איכא", "פרטא", "דדמי", "משני", "צדדין", "מרבינן", "בחד", "צד", "לא", "מרבינן"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph8

def similar (required actual : Nat) := required ≤ actual
def generalEnding (listed comparable : Bool) := listed || comparable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context35ap8.drop 5).take 1 = ["לרבא"]) else
  if p = «rav-yehudah-of-diskarta» then decide ((context35ap8.drop 2).take 3 = ["רב", "יהודה", "מדיסקרתא"]) else
  false

theorem livestock (inGeneral likeDetails : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yehudah-of-diskarta» = true ∧
     (context35ap9.drop 1).take 5 = ["מן", "האי", "ליכא", "למשמע", "מינה"] ∧
     (words.drop 0).take 3 = ["חיה", "בכלל", "בהמה"] ∧
     (words.drop 7).take 4 = ["הא", "כתיב", "בקר", "וצאן"]) ∧
    ((inGeneral && likeDetails) ≠ inGeneral ↔ inGeneral = true ∧ likeDetails = false) := by
  refine ⟨by decide, ?_⟩
  cases inGeneral <;> cases likeDetails <;> decide

theorem precedent (fruit growth : Bool) :
    ((context35bp4.drop 9).take 6 = ["כלל", "בבקר", "ובצאן", "וביין", "ובשכר", "פרט"] ∧
     (context35bp5.drop 12).take 4 = ["פרי", "מפרי", "וגידולי", "קרקע"] ∧
     (words.drop 21).take 4 = ["ומנלן", "דהכי", "הוא", "דתניא"]) ∧
    ((fruit && growth) ≠ (fruit || growth) ↔ fruit ≠ growth) := by
  refine ⟨by decide, ?_⟩
  cases fruit <;> cases growth <;> decide

theorem finalGeneral (l c : Bool) :
    ((words.drop 32).take 9 = ["כללא", "בתרא", "מאי", "אהני", "אהני", "לאוסופי", "כל", "דדמי", "ליה"]) ∧
    (generalEnding l c ≠ l ↔ l = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

theorem finalDetail (n : Nat) :
    ((words.drop 48).take 4 = ["פרטא", "בתראה", "מאי", "אהני"]) ∧
    (¬similar 2 n ↔ n = 0 ∨ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold similar
  omega

theorem onePoint (n : Nat) :
    ((context35bp9.drop 24).take 4 = ["בחד", "צד", "לא", "מרבינן"] ∧
     (words.drop 63).take 6 = ["תרין", "כללי", "ופרטא", "ותרין", "פרטי", "וכללא"] ∧
     (words.drop 73).take 4 = ["מאי", "איכא", "ביני", "וביני"]) ∧
    (similar 1 n ∧ ¬similar 2 n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold similar
  omega

end Talmud.TheEffectOfTheClosingTerm
