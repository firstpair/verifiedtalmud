import VerifiedTalmud.Catalog
/-! 37b:5–10. Abaye distinguishes teachings of Rabbi Yishmael’s school. A king might be needed for conquest. First fruits might follow immediate benefit or the precedent of ḥalla. In the generalizing argument the two texts escape redundancy if an independent objection remains on each side. Hold the applicability of personal obligations outside the land fixed. In the comparison with festivals, weekly Shabbat does not borrow the court’s calendrical declaration. -/
namespace Talmud.TwoPrecedentsForSettlement
open Catalog

def paragraph5 : List String := ["דתנא", "דבי", "ר'", "ישמעאל", "הואיל", "ונאמרו", "ביאות", "בתורה", "סתם", "ופרט", "לך", "הכתוב", "באחד", "מהן", "לאחר", "ירושה", "וישיבה", "אף", "כל", "לאחר", "ירושה", "וישיבה"]
def paragraph6 : List String := ["ואידך", "משום", "דהוה", "מלך", "וביכורים", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]
def paragraph7 : List String := ["ואידך", "צריכי", "דאי", "כתב", "רחמנא", "מלך", "ולא", "כתב", "ביכורים", "הוה", "אמינא", "ביכורים", "דקא", "מיתהני", "לאלתר", "ואי", "כתב", "ביכורים", "ולא", "כתב", "מלך", "הוה", "אמינא", "מלך", "דדרכו", "לכבש", "לאלתר"]
def paragraph8 : List String := ["ואידך", "נכתוב", "רחמנא", "מלך", "ולא", "בעי", "ביכורים", "ואנא", "אמינא", "ומה", "מלך", "דלכבש", "לאחר", "ירושה", "וישיבה", "ביכורים", "לא", "כל", "שכן"]
def paragraph9 : List String := ["ואידך", "אי", "כתב", "הכי", "הוה", "אמינא", "מידי", "דהוה", "אחלה", "קמ\"ל"]
def paragraph10 : List String := ["והשתא", "דאמרת", "חובת", "הגוף", "נוהגת", "בין", "בא\"י", "בין", "בח\"ל", "מושב", "דכתב", "רחמנא", "גבי", "שבת", "ל\"ל", "איצטריך", "ס\"ד", "אמינא", "הואיל", "ובענינא", "דמועדות", "כתיבא", "תיבעי", "קידוש", "כי", "מועדות", "קמ\"ל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context37bp4 : List String := ["אמר", "אביי", "האי", "תנא", "דבי", "ר'", "ישמעאל", "מפיק", "מאידך", "תנא", "דבי", "ר'", "ישמעאל"]
def context37bp5 : List String := ["דתנא", "דבי", "ר'", "ישמעאל", "הואיל", "ונאמרו", "ביאות", "בתורה", "סתם", "ופרט", "לך", "הכתוב", "באחד", "מהן", "לאחר", "ירושה", "וישיבה", "אף", "כל", "לאחר", "ירושה", "וישיבה"]
def necessary (conquest benefit dough : Bool) :=
  (conquest, benefit || dough)
def transfer (exceptions : Bool × Bool) := exceptions.1 && exceptions.2
def requiresCourt (weekly : Bool) := !weekly
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context37bp4.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context37bp5.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (c b d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 3 = ["לאחר", "ירושה", "וישיבה"] ∧
     (words.drop 27).take 4 = ["שני", "כתובים", "הבאים", "כאחד"] ∧
     (words.drop 49).take 4 = ["ביכורים", "דקא", "מיתהני", "לאלתר"] ∧
     (words.drop 74).take 3 = ["ומה", "מלך", "דלכבש"] ∧
     (words.drop 90).take 3 = ["מידי", "דהוה", "אחלה"]) ∧
    (transfer (necessary c b d) = true ↔ c = true ∧ (b = true ∨ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> cases d <;> decide

theorem consequence  :
    ((words.drop 103).take 5 = ["מושב", "דכתב", "רחמנא", "גבי", "שבת"] ∧
     (words.drop 116).take 5 = ["תיבעי", "קידוש", "כי", "מועדות", "קמ\"ל"]) ∧
    (requiresCourt true = false ∧ requiresCourt false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPrecedentsForSettlement
