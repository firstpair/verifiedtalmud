import VerifiedTalmud.Catalog
/-! 14a:3–4. The flags record acceptance of responsibility and a breach at night or by robbers. The flags mark the partners’ courtyard and the inn. Liability for eating and trampling holds in both. -/
namespace Talmud.SharedCourtyardGuarding
open Catalog

def paragraph3 : List String := ["הכי", "קאמר", "אם", "קבל", "עליו", "שמירת", "נזקיו", "חייב", "נפרצה", "בלילה", "או", "שפרצוה", "לסטים", "ויצתה", "והזיקה", "פטור"]
def paragraph4 : List String := ["איני", "והא", "תני", "רב", "יוסף", "חצר", "השותפים", "והפונדק", "חייב", "בהן", "על", "השן", "ועל", "הרגל", "תיובתא", "דרבי", "אלעזר"]

def words : List String := paragraph3 ++ paragraph4
abbrev liable (accepted breached : Bool) := accepted && !breached
abbrev yosefLiable (_partners _inn : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 18).take 3 = ["תני", "רב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 8 = ["נפרצה", "בלילה", "או", "שפרצוה", "לסטים", "ויצתה", "והזיקה", "פטור"]) ∧
    (liable true b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 9 = ["חצר", "השותפים", "והפונדק", "חייב", "בהן", "על", "השן", "ועל", "הרגל"]) ∧
    (yosefLiable a b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SharedCourtyardGuarding
