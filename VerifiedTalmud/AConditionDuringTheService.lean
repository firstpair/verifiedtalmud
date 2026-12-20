import VerifiedTalmud.Catalog
/-! 13a:12. For the arrangement suggested for Rabbi Yehuda’s additional wife, assume the second woman lives. If the first survives then the second divorce takes effect. At the end exactly one household remains in either event. At an earlier stage the first wife is still alive. Count the second marriage then using the eventual outcome of the condition, as the objection does retroactively. -/
namespace Talmud.AConditionDuringTheService
open Catalog

def words : List String := ["אלא", "דאמר", "לה", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תמות", "חברתיך", "אי", "לא", "מיתה", "חברתה", "מיגרשא", "ואי", "מיתה", "הא", "הא", "קיימא", "הא", "ודילמא", "מייתא", "חברתה", "בפלגא", "דעבודה", "ואיגלי", "מלתא"]
def context13ap3 : List String := ["ר'", "יהודה", "אומר", "אף", "אשה", "אחרת", "מתקינין", "לו", "ורבנן", "נמי", "הא", "חיישי", "לשמא", "אמרי", "לך", "רבנן", "טומאה", "שכיחא", "מיתה", "לא", "שכיחא"]
def context13ap6 : List String := ["ומי", "סגי", "ליה", "בתקנתא", "ביתו", "אמר", "רחמנא", "והך", "לאו", "ביתו", "היא", "דמקדש", "לה", "והא", "כמה", "דלא", "כניס", "לה", "לאו", "ביתו", "היא", "דכניס", "לה", "א\"כ", "הוה", "ליה", "שני", "בתים", "ורחמנא", "אמר", "(ויקרא", "טז,", "ו)", "וכפר", "בעדו", "ובעד", "ביתו", "ולא", "בעד", "שני", "בתים"]
def context13bp1 : List String := ["למפרע", "דגיטא", "דהא", "לאו", "גיטא", "הוא", "ועביד", "ליה", "עבודה", "בשני", "בתים", "אלא", "דאמר", "לה", "הרי", "זה", "גיטיך", "על", "מנת", "שתמות", "חברתיך", "ודילמא", "מייתא", "חברתה", "והוה", "ליה", "גיטא", "דהא", "גיטא", "וקם", "ליה", "בלא", "בית"]


def homes (firstAlive divorceEffective : Bool) : Nat :=
  (if firstAlive then 1 else 0) + (if divorceEffective then 0 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context13ap3.drop 1).take 5 = ["יהודה", "אומר", "אף", "אשה", "אחרת"]) else
  false

theorem lastCount (survives : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context13ap6.drop 37).take 4 = ["ולא", "בעד", "שני", "בתים"] ∧
     (words.drop 6).take 5 = ["על", "מנת", "שלא", "תמות", "חברתיך"]) ∧
    (homes survives survives = 1) := by
  refine ⟨by decide, ?_⟩
  cases survives <;> decide

theorem earlierInterval (survives : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context13ap6.drop 37).take 4 = ["ולא", "בעד", "שני", "בתים"] ∧
     (context13bp1.drop 0).take 11 = ["למפרע", "דגיטא", "דהא", "לאו", "גיטא", "הוא", "ועביד", "ליה", "עבודה", "בשני", "בתים"] ∧
     (words.drop 22).take 7 = ["ודילמא", "מייתא", "חברתה", "בפלגא", "דעבודה", "ואיגלי", "מלתא"]) ∧
    (homes true survives ≠ homes survives survives ↔ survives = false) := by
  refine ⟨by decide, ?_⟩
  cases survives <;> decide

end Talmud.AConditionDuringTheService
