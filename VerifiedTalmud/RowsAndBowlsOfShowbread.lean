import VerifiedTalmud.Catalog
/-! 19a:20–21. Treat the two arrangements and two bowls as four distinct requirements. The proposed broader reading of statute motivates the example. The proof addresses only the listed dependencies. -/
namespace Talmud.RowsAndBowlsOfShowbread
open Catalog

def paragraph20 : List String := ["והרי", "לחם", "הפנים", "דכי", "כתיבא", "חוקה", "אאכילה", "כתיבא", "ותנן", "שני", "סדרים", "מעכבין", "זה", "את", "זה", "שני", "בזיכין", "מעכבין", "זה", "את", "זה", "הסדרין", "והבזיכין", "מעכבין", "זה", "את", "זה"]
def paragraph21 : List String := ["אלא", "כל", "היכא", "דכתיבא", "אאכילה", "אכולא", "מילתא", "כתיבא"]

def words : List String := paragraph20 ++ paragraph21
abbrev complete (rowA rowB bowlA bowlB : Bool) := (rowA && rowB) && (bowlA && bowlB)

theorem textualCase (a b c d : Bool) :
    ((words.drop 9).take 6 = ["שני", "סדרים", "מעכבין", "זה", "את", "זה"] ∧
     (words.drop 15).take 6 = ["שני", "בזיכין", "מעכבין", "זה", "את", "זה"]) ∧
    (complete a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 21).take 6 = ["הסדרין", "והבזיכין", "מעכבין", "זה", "את", "זה"] ∧
     (words.drop 27).take 8 = ["אלא", "כל", "היכא", "דכתיבא", "אאכילה", "אכולא", "מילתא", "כתיבא"]) ∧
    (complete true true a b = complete a b true true ∧ complete true true false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RowsAndBowlsOfShowbread
