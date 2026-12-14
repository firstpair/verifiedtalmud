import VerifiedTalmud.Catalog
/-! 116b:2–4. The first flag selects the reason that a matter sure to come to light is not lied about. The other reason depends on her careful inquiry, which a quarrel undermines. The question is left unresolved. The model records the Sages’ conclusion that both may remarry. -/
namespace Talmud.QuarrelAndSingleWitness
open Catalog

def paragraph2 : List String := ["איבעיא", "להו", "עד", "אחד", "בקטטה", "מהו", "מ\"ט", "דעד", "אחד", "מהימן", "משום", "דמילתא", "דעבידא", "לאיגלויי", "לא", "משקר", "הכא", "נמי", "לא", "משקר", "או", "דלמא", "טעמא", "דעד", "אחד", "מהימן", "משום", "דהיא", "דייקא", "ומינסבא", "והכא", "כיון", "דאית", "ליה", "קטטה", "לא", "דייקא", "ומינסבא", "תיקו:"]
def paragraph3 : List String := ["רבי", "יהודה", "אומר", "לעולם", "אינה", "וכו':", "תניא", "אמרו", "לו", "לרבי", "יהודה", "לדבריך", "פקחת", "תנשא", "שוטה", "לא", "תנשא", "אלא", "אחת", "זו", "ואחת", "זו", "תנשא"]
def paragraph4 : List String := ["ההיא", "דאתיא", "לבי", "דינא", "דרבי", "יהודה", "אמרי", "לה", "ספדי", "בעלך", "קרעי", "מאניך", "סתרי", "מזייך", "אלפוה", "שיקרא", "אינהו", "כרבנן", "סבירא", "להו", "אמרי", "תעביד", "הכי", "כי", "היכי", "דלישריה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev believed (exposureReason quarrel : Bool) := exposureReason || !quarrel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 1 = ["יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 4 = ["עד", "אחד", "בקטטה", "מהו"]) ∧
    (believed r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 51).take 11 = ["פקחת", "תנשא", "שוטה", "לא", "תנשא", "אלא", "אחת", "זו", "ואחת", "זו", "תנשא"]) ∧
    ((fun (_shrewd : Bool) => true) a = (fun (_shrewd : Bool) => true) b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.QuarrelAndSingleWitness
