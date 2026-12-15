import VerifiedTalmud.Catalog
/-! 119a:1. Both phrases close with the same reference to a colleague in the academy. The aligned version resolves the abbreviated attribution of the second reading as Elazar. Recognizing a colleague’s place is replaced by receiving the colleague in person. The alternatives remain distinct. -/
namespace Talmud.TheColleagueInTheAcademy
open Catalog

def words : List String := ["זה", "המכיר", "מקום", "חבירו", "בישיבה", "איכא", "דאמרי", "אמר", "ר\"א", "זה", "המקבל", "פני", "חבירו", "בישיבה"]

inductive Reading where | seat | greeting deriving DecidableEq
abbrev readings := [Reading.seat,.greeting]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["זה", "המכיר", "מקום", "חבירו", "בישיבה"] ∧
     (words.drop 9).take 5 = ["זה", "המקבל", "פני", "חבירו", "בישיבה"]) ∧
    (words.count "חבירו" = 2 ∧ words.count "בישיבה" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 4 = ["איכא", "דאמרי", "אמר", "ר\"א"] ∧
     (words.drop 10).take 4 = ["המקבל", "פני", "חבירו", "בישיבה"]) ∧
    (readings.head? = some .seat ∧ readings.getLast? = some .greeting ∧ readings.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheColleagueInTheAcademy
