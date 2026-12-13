import VerifiedTalmud.Catalog

namespace Talmud.SongWindow
open Catalog

/- SOURCE: Rosh Hashanah 30b:10–11.
MODELING: Zeira transmits the remaining-time test. Use total time needed for offerings and libations, followed by song. No decision about silence as a mistake. -/

def enough (p : Person) (remaining : Nat) (service : Nat) (song : Nat) := p=«rav-zera» ∧ (service+song≤remaining)

theorem criterion (remaining : Nat) (service : Nat) (song : Nat) : service≤remaining ∧ ¬enough «rav-zera» remaining service song ↔ service≤remaining ∧ remaining-service<song := by
  unfold enough at *
  grind

theorem consequence (remaining : Nat) (service : Nat) (song : Nat) (h : enough «rav-zera» remaining service song) (d : Nat) : enough «rav-zera» remaining (service+d) song ↔ d≤remaining-(service+song) := by
  unfold enough at *
  grind

end Talmud.SongWindow
