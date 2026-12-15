import VerifiedTalmud.Catalog
/-! 25a:6–7. The flags mark purification water and a tightly bound lid. Purification water is not spared by the lid; the inference is that other things are. The flags mark that the wine is prepared in purity and that it can be brought to the Temple. Ulla: they purify it and leave it until Elijah comes, since it cannot be brought. -/
namespace Talmud.HaverimPurifyInTheGalilee
open Catalog

def paragraph6 : List String := ["והתניא", "אין", "חטאת", "ניצלת", "בצמיד", "פתיל", "מאי", "לאו", "הא", "קדש", "ניצול", "לא", "הא", "מים", "שאינן", "מקודשים", "ניצולין", "בצמיד", "פתיל"]
def paragraph7 : List String := ["והאמר", "עולא", "חברייא", "מדכן", "בגלילא", "מניחין", "ולכשיבא", "אליהו", "ויטהרנה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev sparedByLid (isPurificationWater tightLid : Bool) : Bool := tightLid && !isPurificationWater
abbrev leftUntilElijah (purified canTransport : Bool) : Bool := purified && !canTransport

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 20).take 1 = ["עולא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 1).take 5 = ["אין", "חטאת", "ניצלת", "בצמיד", "פתיל"]) ∧
    (sparedByLid true l = false ∧ sparedByLid false true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 21).take 6 = ["חברייא", "מדכן", "בגלילא", "מניחין", "ולכשיבא", "אליהו"]) ∧
    (leftUntilElijah p true = false ∧ leftUntilElijah true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HaverimPurifyInTheGalilee
