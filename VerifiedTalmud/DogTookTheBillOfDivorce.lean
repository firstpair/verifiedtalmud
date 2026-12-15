import VerifiedTalmud.Catalog
/-! 78b:6–7. Rabbi Eliezer’s case is read in 78b:7 as one where he could guard the bill and she could not; then she is not divorced. Flags: the bill is closer to her, he can guard it, she can guard it. It divorces her when it is closer to her unless only he could guard it. -/
namespace Talmud.DogTookTheBillOfDivorce
open Catalog

def paragraph6 : List String := ["תניא", "נמי", "הכי", "רבי", "אליעזר", "אומר", "כל", "שהוא", "קרוב", "לה", "מלו", "ובא", "כלב", "ונטלו", "אינה", "מגורשת", "אינה", "מגורשת", "כל", "היכי", "תינטריה", "ותיזיל"]
def paragraph7 : List String := ["אלא", "לאו", "ה\"ק", "כל", "שקרוב", "לה", "מלו", "ואילו", "בא", "כלב", "ונטלו", "והוא", "יכול", "לשומרו", "והיא", "אינה", "יכולה", "לשומרו", "אינה", "מגורשת"]

def words : List String := paragraph6 ++ paragraph7
abbrev divorced (closerToHer heGuards sheGuards : Bool) : Bool := closerToHer && !(heGuards && !sheGuards)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 10 = ["כל", "שהוא", "קרוב", "לה", "מלו", "ובא", "כלב", "ונטלו", "אינה", "מגורשת"]) ∧
    (divorced true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c h s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 33).take 9 = ["והוא", "יכול", "לשומרו", "והיא", "אינה", "יכולה", "לשומרו", "אינה", "מגורשת"]) ∧
    (divorced c h s = true ↔ c = true ∧ (h = false ∨ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> cases s <;> decide

end Talmud.DogTookTheBillOfDivorce
