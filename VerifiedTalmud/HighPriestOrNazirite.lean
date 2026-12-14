import VerifiedTalmud.Catalog
/-! 47a:6–7. A true flag marks Rabbi Eliezer’s view, that the High Priest becomes impure. A true flag marks one who brings an offering for his impurity, as a nazirite does. -/
namespace Talmud.HighPriestOrNazirite
open Catalog

def paragraph6 : List String := ["מתני׳", "כהן", "גדול", "ונזיר", "אין", "מיטמאין", "לקרוביהן", "אבל", "מיטמאין", "למת", "מצוה", "היו", "מהלכין", "בדרך", "ומצאו", "מת", "מצוה", "רבי", "אליעזר", "אומר", "יטמא", "כהן", "גדול", "ואל", "יטמא", "נזיר", "וחכמים", "אומרים", "יטמא", "נזיר", "ואל", "יטמא", "כהן", "הדיוט"]
def paragraph7 : List String := ["אמר", "להם", "רבי", "אליעזר", "יטמא", "כהן", "שאינו", "מביא", "קרבן", "על", "טומאתו", "ואל", "יטמא", "נזיר", "שהוא", "מביא", "קרבן", "על", "טומאתו", "אמרו", "לו", "יטמא", "נזיר", "שאין", "קדושתו", "קדושת", "עולם", "ואל", "יטמא", "כהן", "שקדושתו", "קדושת", "עולם:"]

def words : List String := paragraph6 ++ paragraph7
abbrev shouldDefile (bringsOffering : Bool) := !bringsOffering
abbrev priestDefiles (eliezerView : Bool) := eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 1 = ["אליעזר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 6 = ["יטמא", "כהן", "גדול", "ואל", "יטמא", "נזיר"]) ∧
    (priestDefiles v ≠ priestDefiles (!v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 15 = ["יטמא", "כהן", "שאינו", "מביא", "קרבן", "על", "טומאתו", "ואל", "יטמא", "נזיר", "שהוא", "מביא", "קרבן", "על", "טומאתו"]) ∧
    (shouldDefile b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HighPriestOrNazirite
