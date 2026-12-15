import VerifiedTalmud.Catalog
/-! 4b:2–4. First flag: the agent brings a bill from overseas; second: the Sages decree on the one who delivers it there. The first tanna does not decree, so only the bringer declares. The decree flag is the later Rabbis’ view; with it, one who delivers must declare too. -/
namespace Talmud.DecreeOnTheOneWhoDelivers
open Catalog

def paragraph2 : List String := ["רבה", "מתרץ", "לטעמיה", "ורבא", "מתרץ", "לטעמיה", "רבה", "מתרץ", "לטעמיה", "דכולי", "עלמא", "לפי", "שאין", "בקיאין", "לשמה", "והכא", "בגזירת", "מוליך", "אטו", "מביא", "קמיפלגי"]
def paragraph3 : List String := ["דתנא", "קמא", "סבר", "לא", "גזרינן", "מוליך", "אטו", "מביא"]
def paragraph4 : List String := ["ורבנן", "בתראי", "סברי", "גזרינן", "מוליך", "אטו", "מביא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mustDeclare (bringing decreeOnDelivering : Bool) : Bool := bringing || decreeOnDelivering
abbrev view (laterRabbis : Bool) : Bool := laterRabbis

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["ורבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 8 = ["דתנא", "קמא", "סבר", "לא", "גזרינן", "מוליך", "אטו", "מביא"]) ∧
    (mustDeclare true d = true ∧ mustDeclare false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 7 = ["ורבנן", "בתראי", "סברי", "גזרינן", "מוליך", "אטו", "מביא"]) ∧
    (mustDeclare false (view true) = true ∧ mustDeclare false (view false) = false ∧ mustDeclare b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DecreeOnTheOneWhoDelivers
