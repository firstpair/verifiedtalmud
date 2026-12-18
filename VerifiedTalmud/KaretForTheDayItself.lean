import VerifiedTalmud.Catalog
/-! 13b:1–3. The flag says whether the sinner died before the day could atone. He choked on meat and died, or ate just before sunset. -/
namespace Talmud.KaretForTheDayItself
open Catalog

def paragraph1 : List String := ["כרת", "דיממא", "לרבי", "לית", "ליה"]
def paragraph2 : List String := ["אלמה", "לא", "משכחת", "לה", "דאכל", "אומצא", "וחנקיה", "ומית", "אי", "נמי", "דאכל", "סמוך", "לשקיעת", "החמה", "דלא", "הוה", "שהות", "לכפורי", "ליה:"]
def paragraph3 : List String := ["אחד", "ישראל", "ואחד", "כהנים", "ואחד", "כהן", "משוח:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev karet2407 (diedBeforeAtonement : Bool) : Bool := diedBeforeAtonement

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["כרת", "דיממא", "לרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["כרת", "דיממא", "לרבי", "לית", "ליה"]) ∧
    (karet2407 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 4 = ["דאכל", "אומצא", "וחנקיה", "ומית"]) ∧
    (karet2407 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KaretForTheDayItself
