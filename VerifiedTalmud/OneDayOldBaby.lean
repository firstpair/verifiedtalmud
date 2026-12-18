import VerifiedTalmud.Catalog
/-! 44a:6–14. Yes, “a person” of any age. Yes. -/
namespace Talmud.OneDayOldBaby
open Catalog

def paragraph6 : List String := ["ומטמא", "בנגעים", "דכתיב", "(ויקרא", "יג,", "ב)", "אדם", "כי", "יהיה", "בעור", "בשרו", "אדם", "כל", "שהו"]
def paragraph7 : List String := ["ומטמא", "בטמא", "מת", "דכתיב", "(במדבר", "יט,", "יח)", "ועל", "הנפשות", "אשר", "היו", "שם", "נפש", "כל", "דהו"]
def paragraph8 : List String := ["וזוקק", "ליבום", "דכתיב", "(דברים", "כה,", "ה)", "כי", "ישבו", "אחים", "יחדיו", "אחים", "שהיה", "להם", "ישיבה", "אחת", "בעולם"]
def paragraph9 : List String := ["ופוטר", "מן", "היבום", "(דברים", "כה,", "ה)", "ובן", "אין", "לו", "אמר", "רחמנא", "והא", "אית", "ליה"]
def paragraph10 : List String := ["ומאכיל", "בתרומה", "דכתיב", "(ויקרא", "כב,", "יא)", "ויליד", "ביתו", "הם", "יאכלו", "בלחמו", "קרי", "ביה", "יאכילו", "בלחמו"]
def paragraph11 : List String := ["ופוסל", "מן", "התרומה", "(ויקרא", "כב,", "יג)", "וזרע", "אין", "לה", "אמר", "רחמנא", "והא", "אית", "לה"]
def paragraph12 : List String := ["מאי", "איריא", "זרע", "אפילו", "עובר", "נמי", "דכתיב", "כנעוריה", "פרט", "למעוברת"]
def paragraph13 : List String := ["צריכי", "דאי", "כתב", "רחמנא", "וזרע", "אין", "לה", "משום", "דמעיקרא", "חד", "גופא", "והשתא", "תרי", "גופי", "אבל", "הכא", "דמעיקרא", "חד", "גופא", "והשתא", "חד", "גופא", "אימא", "תיכול", "כתב", "רחמנא", "כנעוריה"]
def paragraph14 : List String := ["ואי", "כתב", "רחמנא", "כנעוריה", "משום", "דמעיקרא", "גופה", "סריקא", "והשתא", "גופה", "מליא", "אבל", "הכא", "דמעיקרא", "גופה", "סריקא", "והשתא", "גופה", "סריקא", "אימא", "תיכול", "צריכא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev laws2832 : List String := ["leprosy","corpse","levirate bond","exempts","feeds teruma","disqualifies"]

theorem textualCase  :
    ((words.drop 0).take 14 = ["ומטמא", "בנגעים", "דכתיב", "(ויקרא", "יג,", "ב)", "אדם", "כי", "יהיה", "בעור", "בשרו", "אדם", "כל", "שהו"]) ∧
    (laws2832.head? = some "leprosy") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 74).take 14 = ["ופוסל", "מן", "התרומה", "(ויקרא", "כב,", "יג)", "וזרע", "אין", "לה", "אמר", "רחמנא", "והא", "אית", "לה"]) ∧
    (laws2832.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneDayOldBaby
