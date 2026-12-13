import VerifiedTalmud.Catalog

namespace Talmud.DitchCompletion
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 5:3:5.
MODELING: Scale handbreadths to tenths to retain intermediate widths. For the intermediate class complete to four, leaving sub-three widths in the closed class. -/

def middle (width : Nat) := 30≤width ∧ width<40

def minimum (width : Nat) (addOn : Nat) := width+addOn≥40 ∧ (addOn=0 ∨ width+(addOn-1)<40)

theorem completionRange (width : Nat) (addOn : Nat) : middle width → minimum width addOn → 1≤addOn ∧ addOn≤10 ∧ width+addOn=40 := by
  unfold middle minimum at *
  grind

theorem immediatePermission (width : Nat) (addOn : Nat) : 30≤width → minimum width addOn → (addOn=0 ↔ ¬middle width) := by
  unfold middle minimum at *
  grind

end Talmud.DitchCompletion
