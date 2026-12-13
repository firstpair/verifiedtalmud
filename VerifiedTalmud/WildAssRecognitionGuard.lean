import VerifiedTalmud.Catalog
/-! 59a:15. In Rav Ḥisda’s restricted case the recognition proviso must be satisfied before drawing either conclusion. Absence of an inference is kept distinct from a negative conclusion. In the stated model a negative outcome requires meeting the proviso and lacking the described pattern. -/
namespace Talmud.WildAssRecognitionGuard
open Catalog

def words : List String := ["ואמר", "רב", "חסדא", "היה", "מהלך", "במדבר", "ומצא", "בהמה", "שפיה", "גמום", "ופרסותיה", "חתוכות", "בודק", "בבשרה", "אם", "מהלך", "שתי", "וערב", "בידוע", "שהיא", "טהורה", "ואם", "לאו", "בידוע", "שהיא", "טמאה", "ובלבד", "שיכיר", "ערוד"]

def inference (guard crossed : Bool) : Option Bool := if guard then some crossed else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (guard : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 2 = ["בודק", "בבשרה"] ∧
     (words.drop 15).take 3 = ["מהלך", "שתי", "וערב"] ∧
     (words.drop 26).take 3 = ["ובלבד", "שיכיר", "ערוד"]) ∧
    (inference guard true ≠ inference guard false ↔ guard = true) := by
  refine ⟨by decide, ?_⟩
  cases guard <;> decide

theorem consequence (guard crossed : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 21).take 5 = ["ואם", "לאו", "בידוע", "שהיא", "טמאה"] ∧
     (words.drop 26).take 3 = ["ובלבד", "שיכיר", "ערוד"]) ∧
    (inference guard crossed = some false ↔ guard = true ∧ crossed = false) := by
  refine ⟨by decide, ?_⟩
  cases guard <;> cases crossed <;> decide

end Talmud.WildAssRecognitionGuard
