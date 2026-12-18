import VerifiedTalmud.Catalog
/-! 116a:7. The flags indicate rescue from a fire on Shabbat. The initial reading places ordinary margins alongside the other scrolls under one negative ruling. The final answer treats the scrolls as blank sheets. Both possible decisions about margins of an ordinary Torah scroll remain compatible with that answer when the other scrolls are left in place. -/
namespace Talmud.BlankFoliosAndTheRejectedInference
open Catalog

def words : List String := ["ת\"ש", "הגיליונין", "וספרי", "מינין", "אין", "מצילין", "אותן", "מפני", "הדליקה", "אלא", "נשרפין", "במקומן", "הן", "ואזכרותיהן", "מאי", "לאו", "גליונין", "דספר", "תורה", "לא", "גליונין", "דספרי", "מינין", "השתא", "ספרי", "מינין", "גופייהו", "אין", "מצילין", "גליונין", "מבעיא", "הכי", "קאמר", "וספרי", "מינין", "הרי", "הן", "כגליונים"]

abbrev reading1728 (_torahBlank otherScroll : Bool) := !otherScroll
abbrev proposed1728 (torahBlank otherScroll : Bool) := !torahBlank && !otherScroll

theorem textualCase (t s : Bool) :
    ((words.drop 14).take 5 = ["מאי", "לאו", "גליונין", "דספר", "תורה"] ∧
     (words.drop 19).take 4 = ["לא", "גליונין", "דספרי", "מינין"]) ∧
    (proposed1728 t s = true ↔ t = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 33).take 5 = ["וספרי", "מינין", "הרי", "הן", "כגליונים"]) ∧
    (reading1728 true s = true ∧ reading1728 false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlankFoliosAndTheRejectedInference
