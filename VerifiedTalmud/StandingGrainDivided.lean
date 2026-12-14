import VerifiedTalmud.Catalog
/-! 71b:6–7. Count the locust, the ants and the wind as one cause each. A true flag means the grain had reached a third of its growth. The teaching is the one attributed to Rabbi Meir in the preceding paragraph. -/
namespace Talmud.StandingGrainDivided
open Catalog

def paragraph6 : List String := ["יתיב", "רבה", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "רב", "אחא", "בר", "הונא", "לרבא", "אכלה", "חגב", "קרסמוה", "נמלים", "שברתהו", "הרוח", "הכל", "מודים", "חרש", "מפסיק", "לא", "חרש", "אינו", "מפסיק", "הכל", "מודים", "מאן", "רבי", "מאיר"]
def paragraph7 : List String := ["אי", "אמרת", "בשלמא", "מתני'", "בשלא", "הביאה", "שליש", "ברייתא", "דחרש", "אין", "לא", "חרש", "לא", "בשהביא", "שליש"]

def words : List String := paragraph6 ++ paragraph7
abbrev fitsTeaching (reachedThird : Bool) := !reachedThird

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 30).take 1 = ["מאיר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 6 = ["אכלה", "חגב", "קרסמוה", "נמלים", "שברתהו", "הרוח"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 9 = ["בשלא", "הביאה", "שליש", "ברייתא", "דחרש", "אין", "לא", "חרש", "לא"]) ∧
    (fitsTeaching t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.StandingGrainDivided
