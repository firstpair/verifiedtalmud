import VerifiedTalmud.Catalog
/-! 28b:6–8. The baraita adds that just as unwitting vows are permitted, so are unwitting oaths; flags: unwitting, an oath rather than a vow. Plain Rav Mari is the catalog entry for רב מרי. Yes: the dissolution covers only the four listed kinds, among them unwitting ones. -/
namespace Talmud.UnwittingOathsDissolved
open Catalog

def paragraph6 : List String := ["אמר", "רב", "מרי", "אף", "אנן", "נמי", "תנינא", "(ארבעה", "נדרים", "התירו", "חכמים", "נדרי", "זרוזין", "נדרי", "הבאי", "נדרי", "שגגות", "נדרי", "אונסין)"]
def paragraph7 : List String := ["נדרי", "שגגות", "כיצד", "קונם", "אם", "אכלתי", "ואם", "שתיתי", "ונזכר", "שאכל", "ושתה", "שאיני", "אוכל", "שאיני", "שותה", "שכח", "ואכל", "ושתה", "מותר", "ותני", "עלה", "כשם", "שנדרי", "שגגות", "מותרין", "כך", "שבועות", "שגגות", "מותרות"]
def paragraph8 : List String := ["(שבועות", "שגגות", "ה\"ד", "לאו", "כי", "האי", "גוונא", "שמע", "מינה)"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev binding (unwitting isOath : Bool) : Bool := !unwitting

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "מרי", "אף"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 40).take 8 = ["כשם", "שנדרי", "שגגות", "מותרין", "כך", "שבועות", "שגגות", "מותרות"]) ∧
    (binding true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 11).take 6 = ["נדרי", "זרוזין", "נדרי", "הבאי", "נדרי", "שגגות"]) ∧
    (binding false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.UnwittingOathsDissolved
