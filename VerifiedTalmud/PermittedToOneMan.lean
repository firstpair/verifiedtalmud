import VerifiedTalmud.Catalog
/-! 82b:4–5. The first reading is the one Rabbi Yannai gives for Rabbi Eliezer’s view, and the second is the Rabbis’. Rabbi Eliezer appears by abbreviation and is not linked. She is barred from marrying a priest once the bill is given, so the bill has force. -/
namespace Talmud.PermittedToOneMan
open Catalog

def paragraph4 : List String := ["א\"ר", "ינאי", "משום", "זקן", "אחד", "אמר", "קרא", "(דברים", "כד,", "ב)", "ויצאה", "מביתו", "והלכה", "והיתה", "לאיש", "אחר", "אפילו", "לא", "התירה", "אלא", "לאיש", "אחר", "הרי", "זו", "מגורשת", "ורבנן", "(אמרי", "טעמא", "דר\"א)", "האי", "איש", "לכל", "איש", "ואיש"]
def paragraph5 : List String := ["ורבי", "יוחנן", "אמר", "טעמא", "דר\"א", "מהכא", "(ויקרא", "כא,", "ז)", "ואשה", "גרושה", "מאישה", "לא", "יקחו", "אפילו", "לא", "נתגרשה", "אלא", "מאישה", "נפסלה", "מן", "הכהונה", "אלמא", "הוי", "גיטא"]

def words : List String := paragraph4 ++ paragraph5
abbrev divorcedEliezer (toAll toOne : Bool) := toAll || toOne
abbrev divorcedRabbis (toAll toOne : Bool) := toAll
abbrev barredFromPriest (billGiven permittedToOthers : Bool) := billGiven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 1 = ["ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 9 = ["אפילו", "לא", "התירה", "אלא", "לאיש", "אחר", "הרי", "זו", "מגורשת"]) ∧
    (divorcedEliezer false true = true ∧ divorcedRabbis false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 8 = ["אפילו", "לא", "נתגרשה", "אלא", "מאישה", "נפסלה", "מן", "הכהונה"]) ∧
    (barredFromPriest true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PermittedToOneMan
