import VerifiedTalmud.Catalog
/-! 63a:5–7. Flags: she offered the animal before the act; she consecrated it before the act; a declaration to the Most High counts as delivery to an ordinary person. If she offered it, it is permitted; if she only consecrated it, the answer depends on the last flag. If the declaration does not count as delivery, consecrating is not enough and only offering it permits the animal. The Gemara answers that Rav Hoshaya was asking about that very statement, and the question stands unresolved. The Amora רבי אליעזר quoted here is left unnamed. -/
namespace Talmud.ConsecratedHarlotsHireDilemma
open Catalog

def paragraph5 : List String := ["בעי", "רב", "הושעיא", "קדמה", "והקדישתו", "מהו", "כיון", "דאמר", "מר", "אמירתו", "לגבוה", "כמסירתו", "להדיוט", "כמאן", "דאקריבתיה", "דמי", "או", "דלמא", "השתא", "מיהא", "הא", "קאי", "ואיתיה", "בעיניה"]
def paragraph6 : List String := ["ותפשוט", "מדרבי", "אליעזר", "דא\"ר", "אליעזר", "שקדמה", "והקריבתו", "דוקא", "הקריבתו", "אבל", "הקדישתו", "לא"]
def paragraph7 : List String := ["דרבי", "אליעזר", "גופיה", "קא", "מיבעיא", "ליה", "מאי", "מיפשט", "פשיטא", "ליה", "לרבי", "אליעזר", "דהקריבתו", "דוקא", "אבל", "הקדישתו", "לא", "דהא", "איתיה", "בשעת", "ביאה", "או", "דלמא", "הקריבתו", "פשיטא", "ליה", "והקדישתו", "מספקא", "ליה", "תיקו:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev permittedOffering (sacrificedFirst consecratedFirst declarationIsTransfer : Bool) : Bool := sacrificedFirst || (consecratedFirst && declarationIsTransfer)

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 0).take 3 = ["בעי", "רב", "הושעיא"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 3).take 3 = ["קדמה", "והקדישתו", "מהו"]) ∧
    (permittedOffering true c d = true ∧ permittedOffering false true d = d ∧ permittedOffering false false d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 31).take 5 = ["דוקא", "הקריבתו", "אבל", "הקדישתו", "לא"]) ∧
    (permittedOffering true c false = true ∧ permittedOffering false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConsecratedHarlotsHireDilemma
