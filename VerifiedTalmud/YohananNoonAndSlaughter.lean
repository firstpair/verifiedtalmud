import VerifiedTalmud.Catalog
/-! 97b:6–7. Order noon before slaughter and use strict after for both tests. This compares the timing premises only, without deciding a case exactly at the boundary. Under the same ordering neither proposed cutoff has passed at recovery before noon. -/
namespace Talmud.YohananNoonAndSlaughter
open Catalog

def paragraph6 : List String := ["והא", "מדקאמר", "רבי", "יוחנן", "עלה", "אין", "הפסח", "קרב", "שלמים", "אלא", "שנמצא", "אחר", "שחיטה", "אבל", "קודם", "שחיטה", "לא", "אלמא", "שחיטה", "קבע", "מכלל", "דשמואל", "סבר", "חצות", "קבע"]
def paragraph7 : List String := ["אלא", "שמואל", "כרבי", "סבירא", "ליה", "דאמר", "אבודה", "למיתה", "אזלא", "והא", "כל", "אבודין", "לר'", "מתין", "ואילו", "בפסח", "היכא", "דאבד", "קודם", "חצות", "ונמצא", "קודם", "חצות", "רועה", "קסבר", "קודם", "חצות", "לאו", "אבוד", "הוא", "וקסבר", "חצות", "קבע:"]

def words : List String := paragraph6 ++ paragraph7
def afterCutoff (p : Person) (noon slaughter found : Nat) := (if p = «shmuel-(amora)» then noon else slaughter) < found

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["דשמואל"]) else
  false

theorem textualCase (n s f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 3 = ["רבי", "יוחנן", "עלה"] ∧
     (words.drop 10).take 3 = ["שנמצא", "אחר", "שחיטה"] ∧
     (words.drop 20).take 5 = ["מכלל", "דשמואל", "סבר", "חצות", "קבע"]) ∧
    (n < s → f ≠ s → ((afterCutoff «shmuel-(amora)» n s f ∧ ¬ afterCutoff «rabbi-yochanan-b-napacha» n s f) ↔ n < f ∧ f < s)) := by
  refine ⟨by decide, ?_⟩
  simp [afterCutoff, show «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» by decide] <;> omega

theorem consequence (f n s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 41).take 7 = ["היכא", "דאבד", "קודם", "חצות", "ונמצא", "קודם", "חצות"] ∧
     (words.drop 55).take 3 = ["וקסבר", "חצות", "קבע:"]) ∧
    (f < n → n ≤ s → ¬ afterCutoff «shmuel-(amora)» n s f ∧ ¬ afterCutoff «rabbi-yochanan-b-napacha» n s f) := by
  refine ⟨by decide, ?_⟩
  simp [afterCutoff, show «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» by decide] <;> omega

end Talmud.YohananNoonAndSlaughter
