import VerifiedTalmud.Catalog
/-! 4b:6–7. The baraita says his father-in-law or mother-in-law; the flag records that death. The first flag says the dead is his wife’s parent and not his own. He then keeps mourning in her presence and not away from her. -/
namespace Talmud.MourningBeforeTheWife
open Catalog

def paragraph6 : List String := ["ומי", "שאני", "בין", "אבילות", "דידיה", "לאבילות", "דידה", "והתניא", "מי", "שמת", "חמיו", "או", "חמותו", "אינו", "יכול", "לכוף", "את", "אשתו", "להיות", "כוחלת", "ולהיות", "פוקסת", "אלא", "כופה", "מטתו", "ונוהג", "עמה", "אבילות", "וכן", "היא", "שמת", "חמיה", "או", "חמותה", "אינה", "רשאה", "להיות", "כוחלת", "ולהיות", "פוקסת", "אלא", "כופה", "מטתה", "ונוהגת", "עמו", "אבילות"]
def paragraph7 : List String := ["תני", "באבילות", "דידיה", "הוא", "ישן", "בין", "האנשים", "ואשתו", "ישנה", "בין", "הנשים", "הא", "וכן", "קתני", "כי", "קתני", "אכיחול", "ואפירכוס", "והא", "עמו", "קתני", "מאי", "לאו", "עמו", "במטה", "לא", "עמו", "בבית", "וכדאמר", "ליה", "רב", "לחייא", "בריה", "באפה", "נהוג", "אבילותא", "דלא", "באפה", "לא", "תנהוג", "אבילותא"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayCompelAdornment (herParentDied : Bool) := !herParentDied
abbrev observes (hisInLaw inHerPresence : Bool) := !hisInLaw || inHerPresence

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 76).take 2 = ["רב", "לחייא"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 77).take 2 = ["לחייא", "בריה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 13).take 9 = ["אינו", "יכול", "לכוף", "את", "אשתו", "להיות", "כוחלת", "ולהיות", "פוקסת"]) ∧
    (mayCompelAdornment d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 79).take 8 = ["באפה", "נהוג", "אבילותא", "דלא", "באפה", "לא", "תנהוג", "אבילותא"]) ∧
    (observes true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MourningBeforeTheWife
