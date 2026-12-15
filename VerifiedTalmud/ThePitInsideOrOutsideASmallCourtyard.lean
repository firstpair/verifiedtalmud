import VerifiedTalmud.Catalog
/-! 88a:16–17. Use whole se’a of capacity below the opening. Keep the courtyard below the stated size. Hold capacity fixed while varying only the covering. -/
namespace Talmud.ThePitInsideOrOutsideASmallCourtyard
open Catalog

def paragraph16 : List String := ["מתני׳", "חצר", "שהיא", "פחותה", "מארבע", "אמות", "אין", "שופכין", "בתוכה", "מים", "בשבת", "אא\"כ", "עשו", "לה", "עוקה", "מחזקת", "סאתים", "מן", "הנקב", "ולמטה"]
def paragraph17 : List String := ["בין", "מבחוץ", "בין", "מבפנים", "אלא", "שמבחוץ", "צריך", "לקמור", "מבפנים", "אין", "צריך", "לקמור"]

def words : List String := paragraph16 ++ paragraph17
abbrev adequate (capacity : Nat) (outside arched : Bool) := 2 ≤ capacity ∧ (outside = true → arched = true)

theorem textualCase (n : Nat) :
    ((words.drop 1).take 5 = ["חצר", "שהיא", "פחותה", "מארבע", "אמות"] ∧
     (words.drop 14).take 6 = ["עוקה", "מחזקת", "סאתים", "מן", "הנקב", "ולמטה"]) ∧
    (adequate n false false ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [adequate]

theorem consequence (n : Nat) :
    ((words.drop 25).take 7 = ["שמבחוץ", "צריך", "לקמור", "מבפנים", "אין", "צריך", "לקמור"]) ∧
    ((adequate n true true ∧ ¬ adequate n true false) ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [adequate]

end Talmud.ThePitInsideOrOutsideASmallCourtyard
