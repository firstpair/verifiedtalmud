import VerifiedTalmud.Catalog

namespace Talmud.FestivalOilException
open Catalog

/- SOURCE: Shabbat 24a:1.
MODELING: Restrict to the set already excluded for Sabbath lamps. Hisda's supported exception concerns oil designated for burning. Assume one count per item. -/

def festival (p : Person) (total : Nat) (consecrated : Nat) (permitted : Nat) := p=«rav-chisda» ∧ consecrated≤total ∧ permitted+consecrated=total

theorem whenAllRemainExcluded (total : Nat) (consecrated : Nat) (permitted : Nat) : festival «rav-chisda» total consecrated permitted → (permitted=0 ↔ consecrated=total) := by
  unfold festival at *
  grind

theorem comparisonOfInventories (total : Nat) (consecrated : Nat) (permitted : Nat) : festival «rav-chisda» total consecrated permitted → ∀ c n : Nat, festival «rav-chisda» total c n → permitted<n → c<consecrated ∧ n-permitted=consecrated-c := by
  unfold festival at *
  grind

end Talmud.FestivalOilException
