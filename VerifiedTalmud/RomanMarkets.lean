import VerifiedTalmud.Catalog

namespace Talmud.RomanMarkets
open Catalog

/- SOURCE: Pesachim 118b:10–18.
MODELING: Yishmael’s nested report treated as a counting exercise, not historical demographics. Each included market has all its towers and each tower all floors. -/

def layout (p : Person) (markets : Nat) (towers : Nat) (floors : Nat) := p=«rabbi-yishmael-b-yose» ∧ towers=365*markets ∧ floors=365*towers

theorem aggregateLevels (markets : Nat) (towers : Nat) (floors : Nat) : layout «rabbi-yishmael-b-yose» markets towers floors → markets=365 → floors=48627125 := by
  unfold layout at *
  grind

theorem recoverMarkets (markets : Nat) (towers : Nat) (floors : Nat) : layout «rabbi-yishmael-b-yose» markets towers floors → floors=133225*markets ∧ (floors=48627125 ↔ markets=365) := by
  unfold layout at *
  grind

end Talmud.RomanMarkets
