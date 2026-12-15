import VerifiedTalmud.Catalog
/-! 86a:20–24. Number the three extractions from one. The first is suitable for the lamp. Each harvest contributes one lamp grade and two further grades for meal offerings. Count grades rather than oil volume. -/
namespace Talmud.TheFirstOilOfEachHarvest
open Catalog

def paragraph20 : List String := ["גמ׳", "איבעיא", "להו", "מגרגרו", "תנן", "או", "מגלגלו", "תנן"]
def paragraph21 : List String := ["תא", "שמע", "דתניא", "שמן", "זית", "מזיתו", "מכאן", "אמרו", "זית", "ראשון", "מגלגלו", "בראש", "הזית", "וכונסו", "לבית", "הבד", "וטוחנו", "בריחים", "ונותנו", "בסלין", "שמן", "היוצא", "ממנו", "זה", "היה", "ראשון"]
def paragraph22 : List String := ["טען", "בקורה", "שמן", "היוצא", "ממנו", "זה", "היה", "שני", "וחזר", "ופרק", "טחן", "וטען", "זה", "היה", "שלישי", "הראשון", "למנורה", "והשאר", "למנחות", "וכן", "זית", "שני"]
def paragraph23 : List String := ["וזית", "שלישי", "עוטנו", "בבית", "הבד", "עד", "שילקה", "ומעלה", "לראש", "הגג", "ועושה", "אותו", "כמין", "תמרה", "עד", "שיזובו", "מימיו", "וכונסו", "לבית", "הבד", "וטוחנו", "בריחים", "ונותנו", "בסלין", "ושמן", "היוצא", "ממנו", "זה", "היה", "ראשון"]
def paragraph24 : List String := ["טען", "בקורה", "שמן", "היוצא", "ממנו", "זה", "היה", "שני", "פרק", "חזר", "וטחן", "וטען", "זה", "היה", "שלישי", "הראשון", "למנורה", "והשאר", "למנחות"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev lamp (stage : Nat) := stage = 1
abbrev mealOnly (stage : Nat) := stage = 2 ∨ stage = 3
abbrev grades (harvests : Nat) := (harvests, 2 * harvests)

theorem textualCase (s : Nat) :
    ((words.drop 28).take 6 = ["שמן", "היוצא", "ממנו", "זה", "היה", "ראשון"] ∧
     (words.drop 49).take 4 = ["הראשון", "למנורה", "והשאר", "למנחות"]) ∧
    (1 ≤ s → s ≤ 3 → (mealOnly s ↔ ¬ lamp s)) := by
  refine ⟨by decide, ?_⟩
  unfold mealOnly lamp
  omega

theorem consequence  :
    ((words.drop 53).take 3 = ["וכן", "זית", "שני"] ∧
     (words.drop 56).take 2 = ["וזית", "שלישי"] ∧
     (words.drop 101).take 4 = ["הראשון", "למנורה", "והשאר", "למנחות"]) ∧
    (grades 3 = (3,6) ∧ (grades 3).1 + (grades 3).2 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFirstOilOfEachHarvest
