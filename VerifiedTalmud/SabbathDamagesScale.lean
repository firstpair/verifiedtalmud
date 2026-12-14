import VerifiedTalmud.Catalog

namespace Talmud.SabbathDamagesScale
open Catalog

/- SOURCE: Bava Kamma 37a:19.
MODELING: For the ox with the stated split status, combine independent claims for Sabbath and weekday damage. Use exact units allowing a half award without rounding. -/

def award (p : Person) (weekday : Nat) (sabbath : Nat) (due : Nat) := p=«rabbi-yehudah-b-ilai» ∧ due+due=weekday+sabbath+sabbath

theorem residualLiability (weekday : Nat) (sabbath : Nat) (due : Nat) : award «rabbi-yehudah-b-ilai» weekday sabbath due → (due=weekday+sabbath ↔ weekday=0) := by
  unfold award at *
  grind

theorem reclassification (weekday : Nat) (sabbath : Nat) (due : Nat) : award «rabbi-yehudah-b-ilai» weekday sabbath due → 2≤weekday → award «rabbi-yehudah-b-ilai» (weekday-2) (sabbath+2) (due+1) := by
  unfold award at *
  grind

end Talmud.SabbathDamagesScale
