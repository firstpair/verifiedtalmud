import VerifiedTalmud.Catalog
/-! 73b:11. The first flag says blood was found under one of them, the second that one checked and found herself impure; without such a check all three are impure. The flag says she checked within the span of a menstrual period; Rav Ḥisda requires that. -/
namespace Talmud.ThreeWomenInOneBed
open Catalog

def words : List String := ["פוטרת", "חברותיה", "מאי", "היא", "דתנן", "שלש", "נשים", "שהיו", "ישנות", "במטה", "אחת", "ונמצא", "דם", "תחת", "אחת", "מהן", "כולן", "טמאות", "בדקה", "אחת", "מהן", "ונמצאת", "טמאה", "היא", "טמאה", "וכולן", "טהורות", "אמר", "רב", "חסדא", "שבדקה", "עצמה", "כשיעור", "ווסת"]

abbrev allImpure (bloodFound oneFoundImpure : Bool) : Bool := bloodFound && !oneFoundImpure
abbrev clearsOthers (p : Person) (checkedInTime : Bool) : Bool := decide (p = «rav-chisda») && checkedInTime

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 28).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 7 = ["ונמצא", "דם", "תחת", "אחת", "מהן", "כולן", "טמאות"]) ∧
    (allImpure a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 30).take 4 = ["שבדקה", "עצמה", "כשיעור", "ווסת"]) ∧
    (clearsOthers «rav-chisda» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ThreeWomenInOneBed
