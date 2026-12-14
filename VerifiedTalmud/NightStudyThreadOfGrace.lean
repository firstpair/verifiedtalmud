import VerifiedTalmud.Catalog
/-! 3b:14. The flags record leaving words of Torah and engaging in idle talk. The flag records Torah study at night. -/
namespace Talmud.NightStudyThreadOfGrace
open Catalog

def words : List String := ["אמר", "רבי", "לוי", "כל", "הפוסק", "מדברי", "תורה", "ועוסק", "בדברי", "שיחה", "מאכילין", "לו", "גחלי", "רתמים", "שנאמר", "(איוב", "ל,", "ד)", "הקוטפים", "מלוח", "עלי", "שיח", "ושורש", "רתמים", "לחמם", "אמר", "ריש", "לקיש", "כל", "העוסק", "בתורה", "בלילה", "הקב\"ה", "מושך", "עליו", "חוט", "של", "חסד", "ביום", "שנאמר", "יומם", "יצוה", "ה'", "חסדו", "ובלילה", "שירו", "עמי", "מה", "טעם", "יומם", "יצוה", "ה'", "חסדו", "משום", "דבלילה", "שירו", "עמי"]

abbrev coals (stops idle : Bool) := stops && idle
abbrev grace (night : Bool) := night

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 2).take 1 = ["לוי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 1 = ["לקיש"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 7 = ["כל", "הפוסק", "מדברי", "תורה", "ועוסק", "בדברי", "שיחה"]) ∧
    (coals s i = true ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 28).take 4 = ["כל", "העוסק", "בתורה", "בלילה"]) ∧
    (grace n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NightStudyThreadOfGrace
