import VerifiedTalmud.Catalog
/-! 69a:1–2. The flags mark a sin punished by karet when deliberate and an unwitting act. Only such a sin, done unwittingly, brings a sin offering. The flags mark Munbaz’s view, knowledge of the prohibition and an error about the offering. Munbaz counts such a person as unwitting; the Rabbis do not. -/
namespace Talmud.MunbazAndErrorAboutTheOffering
open Catalog

def paragraph1 : List String := ["(במדבר", "טו,", "כב)", "וכי", "תשגו", "ולא", "תעשו", "את", "כל", "המצות", "האלה", "וכתיב", "(במדבר", "טו,", "ל)", "והנפש", "אשר", "תעשה", "ביד", "רמה", "הוקשו", "כולם", "לע\"ז", "מה", "להלן", "דבר", "שחייבים", "על", "זדונו", "כרת", "ושגגתו", "חטאת", "אף", "כל", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]
def paragraph2 : List String := ["ואלא", "מונבז", "שגגה", "במאי", "כגון", "ששגג", "בקרבן", "ורבנן", "שגגת", "קרבן", "לא", "שמה", "שגגה"]

def words : List String := paragraph1 ++ paragraph2
abbrev bringsSinOffering (karetIfDeliberate unwittingAct : Bool) := karetIfDeliberate && unwittingAct
abbrev unwitting (munbazView knewProhibition erredAboutOffering : Bool) := !knewProhibition || (munbazView && erredAboutOffering)

def inPassage (p : Person) : Bool :=
  if p = «munbaz» then decide ((words.drop 43).take 1 = ["מונבז"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «munbaz» = true ∧
     (words.drop 23).take 9 = ["מה", "להלן", "דבר", "שחייבים", "על", "זדונו", "כרת", "ושגגתו", "חטאת"]) ∧
    (bringsSinOffering false u = false ∧ bringsSinOffering true true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (o : Bool) :
    (inPassage «munbaz» = true ∧
     (words.drop 49).take 6 = ["ורבנן", "שגגת", "קרבן", "לא", "שמה", "שגגה"]) ∧
    (unwitting false true o = false ∧ unwitting true true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MunbazAndErrorAboutTheOffering
