import VerifiedTalmud.Catalog
/-! 3b:12–13. If the sequestering is derived from the inauguration, where everything written is indispensable, it would be indispensable on Yom Kippur too. The first flag is the derivation, the second the rule of the inauguration. The mishna says they prepare another priest but does not say they sequester him, though he may serve. If every detail were indispensable, a priest only prepared could not fit the mishna. -/
namespace Talmud.InaugurationNotIndispensable
open Catalog

def paragraph12 : List String := ["א\"ל", "ריש", "לקיש", "לרבי", "יוחנן", "מהיכא", "קא", "ילפת", "לה", "ממלואים", "אי", "מה", "מלואים", "כל", "הכתוב", "בהן", "מעכב", "בהן", "אף", "הכא", "נמי", "כל", "הכתוב", "בהן", "מעכב", "בהן"]
def paragraph13 : List String := ["וכי", "תימא", "הכי", "נמי", "והתנן", "ומתקינין", "לו", "כהן", "אחר", "ולא", "קתני", "מפרישין", "וכי", "תימא", "מאי", "מתקינין", "מפרישין", "ליתני", "או", "אידי", "ואידי", "מתקינין", "או", "אידי", "ואידי", "מפרישין"]

def words : List String := paragraph12 ++ paragraph13
abbrev indispensable (fromInauguration allIndispensableThere : Bool) : Bool := fromInauguration && allIndispensableThere
abbrev mishnaFits (allIndispensable onlyPrepared : Bool) : Bool := !(allIndispensable && onlyPrepared)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 4 = ["ריש", "לקיש", "לרבי", "יוחנן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["לרבי", "יוחנן", "מהיכא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 8 = ["אי", "מה", "מלואים", "כל", "הכתוב", "בהן", "מעכב", "בהן"]) ∧
    (indispensable true true = true ∧ indispensable false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 7 = ["ומתקינין", "לו", "כהן", "אחר", "ולא", "קתני", "מפרישין"]) ∧
    (mishnaFits true true = false ∧ mishnaFits false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.InaugurationNotIndispensable
