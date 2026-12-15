import VerifiedTalmud.Catalog
/-! 17b:6–7. Number the first day one. The plural reply leaves the length open at this stage. Rabba bar Shmuel supplies the analogy. The one-day interpretation is a question. A week as counting unit, considered in the continuation, gives a different answer. -/
namespace Talmud.RabbasCountingUnitAtShavuot
open Catalog

def paragraph6 : List String := ["ת\"ש", "מי", "שלא", "חג", "שבעת", "ימי", "הפסח", "ושמונת", "ימי", "החג", "ויו\"ט", "הראשון", "של", "עצרת", "שוב", "אינו", "חוגג", "מאי", "לאו", "יו\"ט", "של", "עצרת", "לא", "יום", "טבוח", "אי", "הכי", "ניפשוט", "מינה", "דחד", "יום", "טבוח", "אימא", "ימי", "טבוח"]
def paragraph7 : List String := ["ת\"ש", "דתני", "רבה", "בר", "שמואל", "אמרה", "תורה", "מנה", "ימים", "וקדש", "חדש", "מנה", "ימים", "וקדש", "עצרת", "מה", "חדש", "למנוייו", "אף", "עצרת", "למנוייה", "מאי", "לאו", "גמר", "מחדש", "מה", "חדש", "יום", "אחד", "אף", "עצרת", "יום", "אחד"]

def words : List String := paragraph6 ++ paragraph7
abbrev teacher := «rabbah-bar-shmuel»
abbrev inWindow (span day : Nat) := 1 ≤ day ∧ day ≤ span

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 37).take 3 = ["רבה", "בר", "שמואל"]) else
  false

theorem textualCase (n d : Nat) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 23).take 12 = ["יום", "טבוח", "אי", "הכי", "ניפשוט", "מינה", "דחד", "יום", "טבוח", "אימא", "ימי", "טבוח"]) ∧
    ((inWindow n d ∧ ¬ inWindow 1 d) ↔ 2 ≤ d ∧ d ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold inWindow
  omega

theorem consequence  :
    (inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 36).take 4 = ["דתני", "רבה", "בר", "שמואל"] ∧
     (words.drop 42).take 8 = ["מנה", "ימים", "וקדש", "חדש", "מנה", "ימים", "וקדש", "עצרת"] ∧
     (words.drop 56).take 12 = ["מאי", "לאו", "גמר", "מחדש", "מה", "חדש", "יום", "אחד", "אף", "עצרת", "יום", "אחד"]) ∧
    (teacher = «rabbah-bar-shmuel» ∧ ¬ inWindow 1 2 ∧ inWindow 7 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbasCountingUnitAtShavuot
