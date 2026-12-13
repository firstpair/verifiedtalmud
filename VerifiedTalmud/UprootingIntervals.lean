import VerifiedTalmud.Catalog
/-! 68b:6–7. The answer relaxes the three-occurrence threshold. Taking the alternative as one missed occurrence, as in the aligned English explanation, gives exactly two intermediate counts. Under the same comparison, any count sufficient for the three-occurrence rule also clears the single-occurrence threshold. This counts lapses independently of retrospective impurity. -/
namespace Talmud.UprootingIntervals
open Catalog

def paragraph6 : List String := ["אם", "יש", "לה", "וסת", "נימא", "תהוי", "תיובתא", "דרב", "הונא", "בר", "חייא", "אמר", "שמואל", "דאמר", "רב", "הונא", "בר", "חייא", "אמר", "שמואל", "לומר", "שאין", "האשה", "קובעת", "לה", "וסת", "בימי", "זיבתה"]
def paragraph7 : List String := ["אמר", "לך", "רב", "הונא", "בר", "חייא", "כי", "אמרינן", "אין", "אשה", "קובעת", "לה", "וסת", "בימי", "זיבתה", "דלא", "בעיא", "תלתא", "זימני", "למיעקר", "דאמרינן", "דמיה", "מסולקין", "וכיון", "דדמיה", "מסולקין", "דיה", "שעתה"]

def words : List String := paragraph6 ++ paragraph7
def lapses (regular : Bool) := if regular then 3 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 14).take 4 = ["רב", "הונא", "בר", "חייא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 7 = ["אין", "אשה", "קובעת", "לה", "וסת", "בימי", "זיבתה"] ∧
     (words.drop 43).take 5 = ["דלא", "בעיא", "תלתא", "זימני", "למיעקר"]) ∧
    ((lapses false ≤ n ∧ n < lapses true) ↔ n = 1 ∨ n = 2) := by
  refine ⟨by decide, ?_⟩
  change (1 ≤ n ∧ n < 3) ↔ n = 1 ∨ n = 2
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 5 = ["דלא", "בעיא", "תלתא", "זימני", "למיעקר"] ∧
     (words.drop 54).take 2 = ["דיה", "שעתה"]) ∧
    (lapses true ≤ n → lapses false ≤ n) := by
  refine ⟨by decide, ?_⟩
  change 3 ≤ n → 1 ≤ n
  omega

end Talmud.UprootingIntervals
