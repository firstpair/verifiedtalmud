import VerifiedTalmud.Catalog
/-! 80b:1–2. Assume every mixed portion contains both required kinds in sufficient quantity. In the unmixed two-portion model the portions may have been exchanged. This is a counterexample to guaranteed credit. -/
namespace Talmud.ThePossibilityOfReversedPlacements
open Catalog

def paragraph1 : List String := ["ועוד", "תניא", "בהדיא", "הניתנין", "למעלה", "שנתערבו", "בניתנין", "למטה", "רבי", "אליעזר", "אומר", "יתן", "למעלה", "והתחתונים", "עלו", "לו"]
def paragraph2 : List String := ["ואי", "אמרת", "אין", "בילה", "אמאי", "עלו", "לו", "דילמא", "קיהיב", "עליונים", "למטה", "והתחתונים", "למעלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev bothPlaced (mixed swapped : Bool) := mixed || !swapped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 8 = ["רבי", "אליעזר", "אומר", "יתן", "למעלה", "והתחתונים", "עלו", "לו"]) ∧
    (bothPlaced true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 7 = ["ואי", "אמרת", "אין", "בילה", "אמאי", "עלו", "לו"] ∧
     (words.drop 23).take 6 = ["דילמא", "קיהיב", "עליונים", "למטה", "והתחתונים", "למעלה"]) ∧
    (bothPlaced false s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThePossibilityOfReversedPlacements
