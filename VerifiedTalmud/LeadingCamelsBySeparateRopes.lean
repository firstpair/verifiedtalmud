import VerifiedTalmud.Catalog
/-! 54a:9–10. Hold the method of handling the ropes fixed while varying the linkage. Test the winding proviso for every linkage and grip in this model. -/
namespace Talmud.LeadingCamelsBySeparateRopes
open Catalog

def paragraph9 : List String := ["מתני׳", "ובמה", "אינה", "יוצאה", "לא", "יצא", "גמל", "במטולטלת", "לא", "עקוד", "ולא", "רגול", "וכן", "שאר", "כל", "הבהמות"]
def paragraph10 : List String := ["לא", "יקשור", "גמלים", "זה", "בזה", "וימשוך", "אבל", "מכניס", "חבלים", "לתוך", "ידו", "וימשוך", "ובלבד", "שלא", "יכרוך:"]

def words : List String := paragraph9 ++ paragraph10
abbrev lead (linked held wound : Bool) := !linked && held && !wound

theorem textualCase (h w : Bool) :
    ((words.drop 16).take 6 = ["לא", "יקשור", "גמלים", "זה", "בזה", "וימשוך"] ∧
     (words.drop 22).take 6 = ["אבל", "מכניס", "חבלים", "לתוך", "ידו", "וימשוך"]) ∧
    (lead false h w ≠ lead true h w ↔ h = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (l h : Bool) :
    ((words.drop 28).take 3 = ["ובלבד", "שלא", "יכרוך:"]) ∧
    (lead l h true = false ∧ (lead l h false = true ↔ l = false ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

end Talmud.LeadingCamelsBySeparateRopes
