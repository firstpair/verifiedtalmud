import VerifiedTalmud.Catalog
/-! 163b:4, 163b:5. Model only the two proposed one-line shapes. The document and witnesses on one line have a potentially admissible layout, accounting for the stricter rule beside the court record. In the other reconstruction a single line of text would stand apart from the witnesses. That layout fails, so the same concern does not apply. -/
namespace Talmud.TwoPositionsForASingleLine
open Catalog

def paragraph4 : List String := ["מאי", "שנא", "בין", "עדים", "לאשרתא", "דלמא", "גייז", "לעילאי", "וכתב", "הוא", "ועדיו", "בשיטה", "אחת", "וקסבר", "שטר", "הבא", "הוא", "ועדיו", "בשיטה", "אחת", "כשר"]
def paragraph5 : List String := ["אי", "הכי", "בין", "עדים", "לכתב", "נמי", "דלמא", "גייז", "ליה", "לעילאי", "וכתב", "מאי", "דבעי", "וחתימי", "סהדי", "קא", "סבר", "שטר", "הבא", "הוא", "בשיטה", "אחת", "ועדיו", "בשיטה", "אחרת", "פסול"]
def context163bp3 : List String := ["ורבי", "יוחנן", "אמר", "לא", "שנו", "אלא", "בין", "העדים", "לכתב", "אבל", "בין", "עדים", "לאשרתא", "אפילו", "שיטה", "אחת", "פסול"]
def words : List String := paragraph4 ++ paragraph5

def admittedShape (textLine witnessLine : Nat) := textLine = witnessLine
def oneLineConcern (byCourt : Bool) (line : Nat) := admittedShape line (if byCourt then line else line + 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context163bp3.drop 0).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem court (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["בין", "עדים", "לאשרתא"] ∧
     (words.drop 16).take 5 = ["הוא", "ועדיו", "בשיטה", "אחת", "כשר"]) ∧
    (oneLineConcern true n ∧ ¬ admittedShape n (n+1)) := by
  refine ⟨by decide, ?_⟩
  simp [oneLineConcern, admittedShape]

theorem signature (courtSide : Bool) (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 4 = ["בין", "עדים", "לכתב", "נמי"] ∧
     (words.drop 40).take 7 = ["הוא", "בשיטה", "אחת", "ועדיו", "בשיטה", "אחרת", "פסול"]) ∧
    ((oneLineConcern courtSide n ↔ courtSide = true) ∧ ¬ oneLineConcern false n) := by
  refine ⟨by decide, ?_⟩
  cases courtSide <;> simp [oneLineConcern, admittedShape]

end Talmud.TwoPositionsForASingleLine
