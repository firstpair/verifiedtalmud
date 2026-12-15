import VerifiedTalmud.Catalog
/-! 54b:1–2. The first flag marks the mishna as a list of tereifot, the second that the list is exhaustive. On that reading only the listed cases are tereifot, so Rav Mattana’s case is kosher given the list is exhaustive. The flags are as before. Reish Lakish reads the mishna’s list as precisely the kosher cases, so Rav Mattana’s case, not among them, is a tereifa. -/
namespace Talmud.RavMattanasCaseAndTheGeneralRule
open Catalog

def paragraph1 : List String := ["וחזייה", "לדרב", "מתנא", "דאתיא", "בזה", "הכלל", "מאי", "טעמא", "דדמיא", "לנטולי", "תנא", "אלו", "טרפות", "הני", "הוא", "דטרפה", "הא", "דרב", "מתנא", "כשרה"]
def paragraph2 : List String := ["ור'", "שמעון", "בן", "לקיש", "אמר", "אלו", "כשרות", "דוקא", "תנא", "טרפות", "ותנא", "זה", "הכלל", "וחזייה", "לדרב", "מתנא", "דלא", "אתיא", "בזה", "הכלל", "מ\"ט", "לאו", "לנקובי", "דמיא", "ולא", "לפסוקי", "דמיא", "ולנטולי", "נמי", "לא", "דמיא", "תנא", "אלו", "כשרות", "הני", "הוא", "דכשרות", "הא", "דרב", "מתנא", "טרפה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mattanaKosher (listIsTreifot exhaustive : Bool) : Bool := listIsTreifot && exhaustive

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 1).take 2 = ["לדרב", "מתנא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 7 = ["הני", "הוא", "דטרפה", "הא", "דרב", "מתנא", "כשרה"]) ∧
    (mattanaKosher true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 54).take 7 = ["הני", "הוא", "דכשרות", "הא", "דרב", "מתנא", "טרפה"]) ∧
    (mattanaKosher false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RavMattanasCaseAndTheGeneralRule
