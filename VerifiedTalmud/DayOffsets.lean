import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 8:5:2. Ḥiyya states day eight and day seven for the two enumerated cases.
MODEL: An onset date is day one. Compare the named eligibility dates without extrapolating further purity rules.
-/
namespace Talmud.DayOffsets
open Catalog

def date (v : Person) (first : Bool) (start : Nat) :=
  if v=«rabbi-chiyya» ∧ first then start+7 else start+6

theorem together (a b : Nat) :
    date «rabbi-chiyya» true a = date «rabbi-chiyya» false b ↔ b=a+1 := by
  simp [date]; omega

theorem reverseOrder (a b : Nat) :
    date «rabbi-chiyya» true a < date «rabbi-chiyya» false b ↔ a+2≤b := by
  simp [date]; omega

end Talmud.DayOffsets
