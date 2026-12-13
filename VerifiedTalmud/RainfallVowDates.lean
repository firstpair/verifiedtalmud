import VerifiedTalmud.Catalog
/-! 63a:1–3. DISPUTE The second rainfall governs the vow in Zeira’s explanation. Encode days of Marḥeshvan as numbers and the new moon of Kislev as a separate constructor. -/
namespace Talmud.RainfallVowDates
open Catalog

inductive Date where | day (n : Nat) | kislev deriving DecidableEq
inductive Rain where | first | second | last deriving DecidableEq
def dates (p : Person) (r : Rain) : Date :=
  if p = «rabbi-meir» then match r with
    | .first => .day 3 | .second => .day 7 | .last => .day 23
  else if p = «rabbi-yehudah-b-ilai» then match r with
    | .first => .day 7 | .second => .day 17 | .last => .day 23
  else match r with
    | .first => .day 17 | .second => .day 23 | .last => .kislev

theorem allDifferent (r : Rain) :
    [dates «rabbi-meir» r,dates «rabbi-yehudah-b-ilai» r,dates «rabbi-yose-b-chalafta» r].Nodup ↔ r ≠ .last := by cases r <;> decide

theorem vow :
    dates «rabbi-meir» .second = dates «rabbi-yehudah-b-ilai» .first ∧
    dates «rabbi-yehudah-b-ilai» .second = dates «rabbi-yose-b-chalafta» .first ∧
    dates «rabbi-yose-b-chalafta» .second = dates «rabbi-meir» .last := by decide

end Talmud.RainfallVowDates
