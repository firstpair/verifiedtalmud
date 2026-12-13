import VerifiedTalmud.Catalog
/-! 102a:20. Distinguish the onset of the duty from acquisition by the courtyard. -/
namespace Talmud.CourtyardEggTiming
open Catalog

def words : List String := ["אמר", "רבא", "ביצה", "ביציאת", "רובה", "הוא", "דאיחייבה", "לה", "בשילוח", "ומיקנא", "לא", "קניא", "עד", "דנפלה", "לחצרו", "וכי", "קתני", "חייבות", "בשילוח", "מקמי", "דתיפול", "לחצירו"]

def pending (p : Person) (majority fall t : Nat) := p = «rava» ∧ majority ≤ t ∧ t < fall
theorem existence (m f : Nat) : (∃ t, pending «rava» m f t) ↔ m < f := by
  simp [pending]; constructor
  · rintro ⟨t,h⟩; omega
  · intro h; exact ⟨m,by omega,h⟩
theorem duration (m f t : Nat) (h : m ≤ t) : pending «rava» m f t ↔ t - m < f - m := by
  simp [pending]; omega
theorem endpoints (m f : Nat) (h : m < f) : pending «rava» m f m ∧ ¬ pending «rava» m f f := by
  simp [pending,h]

end Talmud.CourtyardEggTiming
