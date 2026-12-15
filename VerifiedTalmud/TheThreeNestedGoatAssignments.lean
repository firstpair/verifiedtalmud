import VerifiedTalmud.Catalog
/-! 2b:5–7. Number the cases from zero in order of introduction. Levels one, two and three denote New Moon, Festival and Yom Kippur in Shimon ben Yehuda’s report. All three share the first case. The New Moon goat lacks the third case, illustrating why the answer appeals to the common domain. -/
namespace Talmud.TheThreeNestedGoatAssignments
open Catalog

def paragraph5 : List String := ["ר\"ש", "בן", "יהודה", "אומר", "משמו", "שעירי", "ראשי", "חדשים", "מכפרין", "על", "הטהור", "שאכל", "את", "הטמא", "מוסיף", "עליהן", "של", "רגלים", "שמכפרין", "על", "טהור", "שאכל", "את", "הטמא", "ועל", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף"]
def paragraph6 : List String := ["מוסיף", "עליהן", "של", "יום", "הכפורים", "שהן", "מכפרין", "על", "הטהור", "שאכל", "את", "הטמא", "ועל", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף", "ועל", "שאין", "בה", "ידיעה", "בתחלה", "אבל", "יש", "בה", "ידיעה", "בסוף"]
def paragraph7 : List String := ["אמרו", "לו", "מהו", "שיקרבו", "זה", "בזה", "אמר", "להם", "הן", "אמרו", "לו", "אם", "כן", "יהיו", "של", "יום", "הכפורים", "קרבין", "בראשי", "חדשים", "אבל", "היאך", "של", "ראשי", "חדשים", "קרבין", "ביום", "הכפורים", "לכפר", "כפרה", "שאינה", "שלה", "אמר", "להם", "כולן", "באין", "לכפר", "על", "טומאת", "מקדש", "וקדשיו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev covers (level caseNo : Nat) := caseNo < level
abbrev containsAll (donor target : Nat) := ∀ i, covers target i → covers donor i

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 0).take 3 = ["ר\"ש", "בן", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 5).take 4 = ["שעירי", "ראשי", "חדשים", "מכפרין"] ∧
     (words.drop 14).take 4 = ["מוסיף", "עליהן", "של", "רגלים"] ∧
     (words.drop 32).take 5 = ["מוסיף", "עליהן", "של", "יום", "הכפורים"]) ∧
    (containsAll 2 1 ∧ containsAll 3 2 ∧ ¬ covers 1 1 ∧ ¬ covers 2 2) := by
  refine ⟨by decide, ?_⟩
  unfold containsAll covers
  exact ⟨by intro i h; omega, by intro i h; omega, by decide, by decide⟩

theorem consequence  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 82).take 8 = ["אבל", "היאך", "של", "ראשי", "חדשים", "קרבין", "ביום", "הכפורים"] ∧
     (words.drop 96).take 7 = ["כולן", "באין", "לכפר", "על", "טומאת", "מקדש", "וקדשיו"]) ∧
    (covers 1 0 ∧ covers 3 0 ∧ ¬ containsAll 1 3) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,by decide,fun h => (by decide : ¬ covers 1 2) (h 2 (by decide))⟩

end Talmud.TheThreeNestedGoatAssignments
