import VerifiedTalmud.Catalog
/-! 81a:4–6. Among two possible intended meanings of “writing,” literal writing is always linguistically available. The question in Shmuel’s case concerns local usage that can also denote delivery. Model only the semantics of the report. A possible interpretation does not establish an event. -/
namespace Talmud.ShmuelWritingAmbiguity
open Catalog

def paragraph4 : List String := ["שלח", "ליה", "תצא", "והדבר", "צריך", "בדיקה", "מאי", "היא", "אילימא", "דאי", "מבטלינן", "קלא", "או", "לא", "מבטלינן", "והא", "נהרדעא", "אתריה", "דשמואל", "היא", "ובנהרדעא", "לא", "מבטלי", "קלא", "אלא", "דאי", "קרו", "לנתינה", "כתיבה"]
def paragraph5 : List String := ["וכי", "קרו", "לנתינה", "כתיבה", "לכתיבה", "גופה", "מי", "לא", "קרו", "לה", "כתיבה"]
def paragraph6 : List String := ["אין", "דאי", "מיגליא", "מילתא", "דקרו", "לנתינה", "כתיבה", "דלמא", "נתן", "קאמרי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev compatible (broad delivered : Bool) := !delivered || broad

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["דשמואל"]) else
  false

theorem textualCase (broad : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 4 = ["דאי", "קרו", "לנתינה", "כתיבה"] ∧
     (words.drop 47).take 3 = ["דלמא", "נתן", "קאמרי"]) ∧
    ((compatible broad false && compatible broad true) = true ↔ broad = true) := by
  refine ⟨by decide, ?_⟩
  cases broad <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 7 = ["לכתיבה", "גופה", "מי", "לא", "קרו", "לה", "כתיבה"]) ∧
    (compatible true d ≠ compatible false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShmuelWritingAmbiguity
