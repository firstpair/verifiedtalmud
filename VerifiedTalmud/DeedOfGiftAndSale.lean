import VerifiedTalmud.Catalog
/-! 26a:7–9. The first flag marks a gift; the second that the price was paid. He takes the whole case as a gift, worded as a sale to strengthen the recipient; a gift needs no payment. Rav Hamnuna, who raises the objection, has namesakes and is not linked. -/
namespace Talmud.DeedOfGiftAndSale
open Catalog

def paragraph7 : List String := ["ובשטר:", "מנלן", "אילימא", "משום", "דכתיב", "(ירמיהו", "לב,", "מד)", "וכתוב", "בספר", "וחתום", "והעד", "עדים", "והאמרת", "שטר", "ראיה", "בעלמא", "הוא", "אלא", "מהכא", "(ירמיהו", "לב,", "יא)", "ואקח", "את", "ספר", "המקנה", "אמר", "שמואל", "לא", "שנו", "אלא", "בשטר", "מתנה", "אבל", "במכר", "לא", "קנה", "עד", "שיתן", "לו", "דמים"]
def paragraph8 : List String := ["מתיב", "רב", "המנונא", "בשטר", "כיצד", "כתב", "לו", "על", "הנייר", "או", "על", "החרס", "אע\"פ.", "שאין", "בהם", "שוה", "פרוטה", "שדי", "מכורה", "לך", "שדי", "נתונה", "לך", "הרי", "זו", "מכורה", "ונתונה", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "במוכר", "שדהו", "מפני", "רעתה"]
def paragraph9 : List String := ["רב", "אשי", "אמר", "במתנה", "ביקש", "ליתנה", "לו", "ולמה", "כתב", "לו", "לשון", "מכר", "כדי", "ליפות", "את", "כוחו:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev acquiredByDeed (gift paid : Bool) := gift || paid

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 27).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-ashi» then decide ((words.drop 79).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 13 = ["לא", "שנו", "אלא", "בשטר", "מתנה", "אבל", "במכר", "לא", "קנה", "עד", "שיתן", "לו", "דמים"]) ∧
    (acquiredByDeed false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 82).take 13 = ["במתנה", "ביקש", "ליתנה", "לו", "ולמה", "כתב", "לו", "לשון", "מכר", "כדי", "ליפות", "את", "כוחו:"]) ∧
    (acquiredByDeed true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DeedOfGiftAndSale
