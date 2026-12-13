import VerifiedTalmud.Catalog
/-! 76b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.OilAndFuelArgument
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "בריה", "דר\"ש", "בן", "פזי", "דמסיק", "להו", "לשם", "עצים", "דתניא", "רבי", "אליעזר", "אומר", "(ויקרא", "ב,", "יב)", "לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-eliezer-b-hyrcanus» then atWords ["רבי", "אליעזר", "אומר"] else
  []

theorem premise :
    witness «rabbi-eliezer-b-hyrcanus» = [12] ∧
    atWords ["דמסיק", "להו", "לשם", "עצים"] = [7] ∧
    atWords ["דתניא", "רבי", "אליעזר", "אומר"] = [11] := by decide

theorem analysis :
    witness «rabbi-eliezer-b-hyrcanus» = [12] ∧
    atWords ["לריח", "ניחוח", "אי", "אתה", "מעלה"] = [18] ∧
    atWords ["אבל", "אתה", "מעלה"] = [23] := by decide

end Talmud.OilAndFuelArgument
