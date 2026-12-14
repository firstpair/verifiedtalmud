import VerifiedTalmud.Catalog
/-! 16a:7–9. Compare the exact two-word forms following the introduction and the objection. The comparison does not equate the two interpretations. The phrase before the claim of ambiguity differs from the initial phrase at its first word and shares the second. -/
namespace Talmud.AshiOathPronunciation
open Catalog

def paragraph7 : List String := ["רב", "אשי", "אמר", "שאוכל", "דשבועה", "שאי", "אוכל", "קאמר", "אם", "כן", "פשיטא", "מאי", "למימרא", "מהו", "דתימא", "מיקם", "לישנא", "היא", "דאיתקיל", "ליה", "קא", "משמע", "לן"]
def paragraph8 : List String := ["אביי", "לא", "אמר", "טעם", "כרב", "אשי", "דלא", "קתני", "שאי", "אוכל"]
def paragraph9 : List String := ["ורב", "אשי", "נאדי", "מן", "טעם", "דאביי", "קסבר", "שלא", "אוכל", "נמי", "משמע", "שתי", "לשונות", "היו", "מסרבין", "בו", "לאכול", "ואמר", "לא", "אכילנא", "לא", "אכילנא", "ואמר", "נמי", "שבועה", "בין", "שאוכל", "בין", "שלא", "אוכל", "הדין", "אכילנא", "משמע", "דאמר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def initial : Nat := 5
def objection : Nat := 29
def ambiguity : Nat := 42

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «abaye» then decide ((words.drop 23).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["רב", "אשי", "אמר"] ∧
     (words.drop 5).take 3 = ["שאי", "אוכל", "קאמר"] ∧
     (words.drop 23).take 10 = ["אביי", "לא", "אמר", "טעם", "כרב", "אשי", "דלא", "קתני", "שאי", "אוכל"]) ∧
    ((words.drop initial).take 2 = (words.drop (objection+2)).take 2 ∧ initial < objection) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 33).take 6 = ["ורב", "אשי", "נאדי", "מן", "טעם", "דאביי"] ∧
     (words.drop 40).take 6 = ["שלא", "אוכל", "נמי", "משמע", "שתי", "לשונות"]) ∧
    (words[initial]? ≠ words[ambiguity-2]? ∧ words[initial+1]? = words[ambiguity-1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiOathPronunciation
