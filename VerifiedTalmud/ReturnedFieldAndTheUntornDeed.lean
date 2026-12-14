import VerifiedTalmud.Catalog
/-! 16b:12–14. The first flag says the field was paid back, the second that the buyer tore up the deed or wrote a new one. Rava says he caused his own loss by not tearing or replacing the deed when paid. With a loan, the lender may have been put off (“I will pay tomorrow”), so not tearing the note is no fault of his. -/
namespace Talmud.ReturnedFieldAndTheUntornDeed
open Catalog

def paragraph12 : List String := ["אלא", "אמר", "רבא", "התם", "היינו", "טעמא", "דאמרי", "איהו", "הוא", "דאפסיד", "אנפשיה", "דבעידנא", "דפרעיה", "אבעי", "ליה", "למקרעיה", "לשטריה", "א\"נ", "למכתב", "שטרא", "אחרינא", "עילויה"]
def paragraph13 : List String := ["דמדינא", "ארעא", "לא", "בעיא", "למיהדר", "ומשום", "(דברים", "ו,", "יח)", "ועשית", "הישר", "והטוב", "בעיני", "ה'", "הוא", "דאמור", "רבנן", "תהדר", "הלכך", "מרישא", "הוא", "דקא", "זבין", "איבעי", "ליה", "למכתב", "שטר", "זביני"]
def paragraph14 : List String := ["גבי", "שטר", "חוב", "מאי", "איכא", "למימר", "אם", "איתא", "דפרעיה", "איבעי", "ליה", "למיקרעיה", "לשטריה", "אימור", "אשתמוטי", "קא", "משתמיט", "ליה", "דא\"ל", "למחר", "יהבנא", "לך", "דהשתא", "ליתיה", "גבאי", "אי", "נמי", "אפשיטי", "דספרא", "זייר", "ליה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev ownFault (repaid toreOrRewrote : Bool) : Bool := repaid && !toreOrRewrote
abbrev faultWithLoan (deflected repaid : Bool) : Bool := repaid && !deflected

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "התם"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["אבעי", "ליה", "למקרעיה", "לשטריה"]) ∧
    (ownFault true false = true ∧ ownFault true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 63).take 5 = ["אימור", "אשתמוטי", "קא", "משתמיט", "ליה"]) ∧
    (faultWithLoan true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReturnedFieldAndTheUntornDeed
