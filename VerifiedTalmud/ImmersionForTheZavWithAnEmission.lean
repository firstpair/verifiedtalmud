import VerifiedTalmud.Catalog
/-! 21b:18–19. First flag: the person was fit for immersion before the emission; second: the view of Rabbi Yehuda. A zav who saw a seminal emission was not fit at the outset, and Rabbi Yehuda exempts him while the Rabbis obligate him. The same flags. She was fit for immersion at the outset, so for the Rabbis her obligation is obvious; the clause is needed only for Rabbi Yehuda. -/
namespace Talmud.ImmersionForTheZavWithAnEmission
open Catalog

def paragraph18 : List String := ["וכי", "תימא", "ה\"ה", "דאפילו", "בעל", "קרי", "גרידא", "נמי", "פטר", "רבי", "יהודה", "והאי", "דקא", "מפלגי", "בזב", "שראה", "קרי", "להודיעך", "כחן", "דרבנן", "אימא", "סיפא", "המשמשת", "וראתה", "דם", "צריכה", "טבילה"]
def paragraph19 : List String := ["למאן", "קתני", "לה", "אילימא", "לרבנן", "פשיטא", "השתא", "ומה", "זב", "שראה", "קרי", "דמעיקרא", "לאו", "בר", "טבילה", "הוא", "מחייבי", "רבנן", "המשמשת", "וראתה", "דם", "דמעיקרא", "בת", "טבילה", "היא", "לא", "כל", "שכן", "אלא", "לאו", "ר'", "יהודה", "היא", "ודוקא", "קתני", "לה"]

def words : List String := paragraph18 ++ paragraph19
abbrev needsImmersion (fitAtOutset yehudaView : Bool) : Bool := fitAtOutset || !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 3 = ["פטר", "רבי", "יהודה"]) ∧
    (needsImmersion false true = false ∧ needsImmersion false false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 7 = ["המשמשת", "וראתה", "דם", "דמעיקרא", "בת", "טבילה", "היא"]) ∧
    (needsImmersion true y = true ∧ needsImmersion false y = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ImmersionForTheZavWithAnEmission
