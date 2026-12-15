import VerifiedTalmud.Catalog
/-! 52b:9–10. Reporters are numbered 0 and 1. One report has Rabbi Yoḥanan rule like Abba Yosei ben Dostai, against his rule to follow an anonymous mishna. Two amoraim disagree about Rabbi Yoḥanan’s view: the other reports him following the anonymous mishna. -/
namespace Talmud.YohananRulesLikeAbbaYosei
open Catalog

def paragraph9 : List String := ["א\"ר", "יוחנן", "הלכה", "כאבא", "יוסי", "בן", "דוסתאי", "ומי", "א\"ר", "יוחנן", "הכי", "והא", "א\"ר", "יוחנן", "הלכה", "כסתם", "משנה", "ותנן", "חמשה", "קמצין", "הן"]
def paragraph10 : List String := ["אמוראי", "נינהו", "ואליבא", "דרבי", "יוחנן:"]

def words : List String := paragraph9 ++ paragraph10
abbrev followsAbbaYosei (reporter : Nat) : Bool := reporter == 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «abba-yose-b-dostai» then decide ((words.drop 3).take 4 = ["כאבא", "יוסי", "בן", "דוסתאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abba-yose-b-dostai» = true ∧
     (words.drop 2).take 5 = ["הלכה", "כאבא", "יוסי", "בן", "דוסתאי"]) ∧
    (followsAbbaYosei 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abba-yose-b-dostai» = true ∧
     (words.drop 21).take 3 = ["אמוראי", "נינהו", "ואליבא"]) ∧
    (followsAbbaYosei 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananRulesLikeAbbaYosei
