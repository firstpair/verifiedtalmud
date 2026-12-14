import VerifiedTalmud.Catalog
/-! 5a:10–11. A true flag marks the cloth used before relations. She hurries before relations and does not examine thoroughly. The flag is read as both “before” and “hurried.” -/
namespace Talmud.ExaminationBeforeRelations
open Catalog

def paragraph10 : List String := ["והמשמשת", "בעדים", "כו'", "אמר", "רב", "יהודה", "אמר", "שמואל", "עד", "שלפני", "תשמיש", "אינו", "ממעט", "כפקידה"]
def paragraph11 : List String := ["מ\"ט", "אמר", "רב", "קטינא", "מתוך", "שמהומה", "לביתה", "וכי", "מהומה", "לביתה", "מאי", "הוי", "מתוך", "שמהומה", "לביתה", "אינה", "מכנסת", "לחורין", "ולסדקין"]

def words : List String := paragraph10 ++ paragraph11
abbrev reduces (before : Bool) := !before
abbrev thorough (hurried : Bool) := !hurried

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["אמר", "שמואל", "עד"]) else
  if p = «rav-ketina» then decide ((words.drop 16).take 2 = ["רב", "קטינא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ketina» = true ∧
     (words.drop 8).take 6 = ["עד", "שלפני", "תשמיש", "אינו", "ממעט", "כפקידה"]) ∧
    (reduces b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ketina» = true ∧
     (words.drop 18).take 3 = ["מתוך", "שמהומה", "לביתה"]) ∧
    (thorough h = reduces h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ExaminationBeforeRelations
