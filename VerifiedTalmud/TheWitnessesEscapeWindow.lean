import VerifiedTalmud.Catalog
/-! 12a:9. Represent the possible times by a closed interval. Assume the witnesses are shown to be elsewhere throughout a second interval. This models the objection. Let the allowed error extend a positive number of units past the stated hour. No particular error allowance is decided here. -/
namespace Talmud.TheWitnessesEscapeWindow
open Catalog

def words : List String := ["ואי", "אמרת", "טעי", "איניש", "כולי", "האי", "חקירות", "דאיזו", "שעה", "נמי", "עדות", "שאי", "אתה", "יכול", "להזימה", "היא", "דאמרי", "מטעי", "קטעינן"]

abbrev excluded (early late start stop : Nat) := start ≤ early ∧ late ≤ stop

theorem textualCase (a b s t : Nat) :
    ((words.drop 6).take 10 = ["חקירות", "דאיזו", "שעה", "נמי", "עדות", "שאי", "אתה", "יכול", "להזימה", "היא"]) ∧
    (a ≤ b → (excluded a b s t ↔ ∀ h : Nat, a ≤ h → h ≤ b → s ≤ h ∧ h ≤ t)) := by
  refine ⟨by decide, ?_⟩
  unfold excluded
  intro hab
  constructor
  · intro h x l u
    omega
  · intro h
    exact ⟨(h a (by omega) hab).1,(h b hab (by omega)).2⟩

theorem consequence (h d : Nat) :
    ((words.drop 16).take 3 = ["דאמרי", "מטעי", "קטעינן"]) ∧
    (0 < d → ¬ excluded h (h+d) h h) := by
  refine ⟨by decide, ?_⟩
  unfold excluded
  omega

end Talmud.TheWitnessesEscapeWindow
