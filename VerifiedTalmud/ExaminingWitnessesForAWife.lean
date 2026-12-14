import VerifiedTalmud.Catalog
/-! 122b:6–7. A true flag marks testimony that stayed consistent under repeated questioning. The opposing view is given under an abbreviation and is not linked. -/
namespace Talmud.ExaminingWitnessesForAWife
open Catalog

def paragraph6 : List String := ["אמר", "לו", "לא", "כך", "אמרת", "לי", "יוחנן", "בן", "יונתן", "דמכפר", "שיחיא", "אריה", "אמר", "ליה", "לא", "אלא", "כך", "אמרתי", "לך", "יוחנן", "בן", "יונתן", "אריה", "דמכפר", "שיחיא", "ודקדק", "עליו", "שנים", "ושלשה", "פעמים", "וכיון", "את", "דבריו", "והשיא", "רבי", "טרפון", "את", "אשתו"]
def paragraph7 : List String := ["תנאי", "היא", "דתניא", "אין", "בודקין", "עדי", "נשים", "בדרישה", "וחקירה", "דברי", "ר\"ע", "רבי", "טרפון", "אומר", "בודקין"]

def words : List String := paragraph6 ++ paragraph7
abbrev permitted (consistent : Bool) := consistent
abbrev examines (p : Person) : Option Bool := if p = «rabbi-tarfon» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 34).take 2 = ["רבי", "טרפון"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 30).take 8 = ["וכיון", "את", "דבריו", "והשיא", "רבי", "טרפון", "את", "אשתו"]) ∧
    (permitted c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 49).take 4 = ["רבי", "טרפון", "אומר", "בודקין"]) ∧
    (examines «rabbi-tarfon» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExaminingWitnessesForAWife
