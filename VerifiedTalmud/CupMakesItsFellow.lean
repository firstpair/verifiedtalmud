import VerifiedTalmud.Catalog
/-! 34b:5–6. The question asks if the other cup is rejected or is remainder. One verse says its blood and the other all its blood. -/
namespace Talmud.CupMakesItsFellow
open Catalog

def paragraph5 : List String := ["רב", "ירמיה", "מדיפתי", "מתני", "הכי", "בעא", "מיניה", "אביי", "(מרבא)", "[מרבה]", "כוס", "מהו", "שיעשה", "את", "חבירו", "דחוי", "או", "שירים"]
def paragraph6 : List String := ["אמר", "ליה", "פלוגתא", "דרבי", "אלעזר", "ברבי", "שמעון", "ורבנן", "דתניא", "למעלה", "הוא", "אומר", "(ויקרא", "ד,", "כה)", "את", "דמו", "ישפך", "למטה", "הוא", "אומר", "(ויקרא", "ד,", "ל)", "ואת", "כל", "דמה", "ישפך"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 22).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (d r : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 10).take 8 = ["כוס", "מהו", "שיעשה", "את", "חבירו", "דחוי", "או", "שירים"]) ∧
    (d = 1 → r = 1 → d + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u l : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 33).take 3 = ["את", "דמו", "ישפך"] ∧
     (words.drop 42).take 4 = ["ואת", "כל", "דמה", "ישפך"]) ∧
    (u = 1 → l = 1 → u + l = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CupMakesItsFellow
