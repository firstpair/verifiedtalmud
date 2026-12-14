import VerifiedTalmud.Catalog
/-! 60b:5–6. The flags mark plague and famine in the city. In a plague Rava shut his windows, because death comes in at the windows. In famine one should leave, as Abram went down to Egypt; the model never keeps a person inside during famine. -/
namespace Talmud.WindowsClosedInThePlague
open Catalog

def paragraph5 : List String := ["רבא", "בעידן", "רתחא", "הוי", "סכר", "כוי", "דכתי'", "(ירמיהו", "ט,", "כ)", "כי", "עלה", "מות", "בחלונינו"]
def paragraph6 : List String := ["ת\"ר", "רעב", "בעיר", "פזר", "רגליך", "שנא'", "(בראשית", "יב,", "י)", "ויהי", "רעב", "בארץ", "וירד", "אברם", "מצרימה", "[לגור]", "(ויגר)", "שם", "ואומר", "(מלכים", "ב", "ז,", "ד)", "אם", "אמרנו", "נבא", "העיר", "והרעב", "בעיר", "ומתנו", "שם"]

def words : List String := paragraph5 ++ paragraph6
abbrev stayInside (plague famine : Bool) := plague && !famine

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "בעידן"]) else
  if p = «abraham» then decide ((words.drop 26).take 3 = ["וירד", "אברם", "מצרימה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 3).take 3 = ["הוי", "סכר", "כוי"]) ∧
    (stayInside true false = true ∧ stayInside false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 15).take 4 = ["רעב", "בעיר", "פזר", "רגליך"]) ∧
    (stayInside p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WindowsClosedInThePlague
