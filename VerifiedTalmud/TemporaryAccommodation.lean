import VerifiedTalmud.Catalog

namespace Talmud.TemporaryAccommodation
open Catalog

/- SOURCE: Ketubot 75a:9.
MODELING: Model Ashi's distinction by the coverage duration needed for the respective setting. All quantities are abstract periods, not practical advice. -/

def short (p : Person) (service : Nat) (span : Nat) := p=«rav-ashi» ∧ service≤span

def sustained (span : Nat) (lasting : Nat) := lasting≤span

theorem separationRange (service : Nat) (span : Nat) (lasting : Nat) : short «rav-ashi» service span ∧ ¬sustained span lasting ↔ service≤span ∧ span<lasting := by
  unfold short sustained at *
  grind

theorem equalHorizons (service : Nat) (span : Nat) (lasting : Nat) : lasting≤service → short «rav-ashi» service span → sustained span lasting := by
  unfold short sustained at *
  grind

end Talmud.TemporaryAccommodation
