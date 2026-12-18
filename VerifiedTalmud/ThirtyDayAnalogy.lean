import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDayAnalogy
open Catalog

/- SOURCE: Kiddushin 19b:7–10.
MODELING: Yose son of Judah is linked to the thirty-day analogy. Test an intervening betrothal strictly after the first declaration and before the deferred date. -/

def thirtyDayAnalogy (p : Person) (start : Nat) (second : Nat) := p=«rabbi-yose-b-yehudah» ∧ (start<second ∧ second<start+30)

def attribution10 : List String := ["אלא", "אמר", "רב", "אחא", "בריה", "דרבא", "משל", "לר'", "יוסי", "בר'", "יהודה", "פשיטא"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((attribution10.drop 2).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rava» then decide ((attribution10.drop 5).take 1 = ["דרבא"]) else
  false

theorem criterion (start : Nat) (second : Nat) : (participant «rav-aha-b-rava» = true ∧
     participant «rava» = true) ∧
    (thirtyDayAnalogy «rabbi-yose-b-yehudah» start second ↔ 1≤second-start ∧ second-start≤29) := by
  refine ⟨by decide, ?_⟩
  unfold thirtyDayAnalogy at *
  grind

theorem consequence (start : Nat) (second : Nat) : (participant «rav-aha-b-rava» = true ∧
     participant «rava» = true) ∧
    (thirtyDayAnalogy «rabbi-yose-b-yehudah» start second ∧ ¬thirtyDayAnalogy «rabbi-yose-b-yehudah» start (second+1) ↔ second=start+29) := by
  refine ⟨by decide, ?_⟩
  unfold thirtyDayAnalogy at *
  grind

end Talmud.ThirtyDayAnalogy
