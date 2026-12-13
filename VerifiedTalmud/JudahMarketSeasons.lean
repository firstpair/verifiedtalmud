import VerifiedTalmud.Catalog
/-! 31b:7. INTERSECTION Judah’s enumerated occasions for selling grain and wine, excluding the subsequent open period. -/
namespace Talmud.JudahMarketSeasons
open Catalog

inductive Season where | beforeSeed | sowing | passover | weeks | booths deriving DecidableEq
def times (p : Person) (wine : Bool) : List Season :=
  if p = «rabbi-yehudah-b-ilai» then if wine then [.passover,.weeks,.booths] else [.beforeSeed,.sowing,.passover] else []

theorem shared (s : Season) :
    (s ∈ times «rabbi-yehudah-b-ilai» true ∧ s ∈ times «rabbi-yehudah-b-ilai» false) ↔ s = .passover := by
  cases s <;> decide

theorem coverage (s : Season) : s ∈ times «rabbi-yehudah-b-ilai» true ∨ s ∈ times «rabbi-yehudah-b-ilai» false := by
  cases s <;> decide

end Talmud.JudahMarketSeasons
