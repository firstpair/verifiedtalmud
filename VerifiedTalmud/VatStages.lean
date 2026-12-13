import VerifiedTalmud.Catalog

namespace Talmud.VatStages
open Catalog

/- SOURCE: Avodah Zarah 56a:5–7.
MODELING: Akiva’s barrel stage versus the earlier vat test for tithing. Assume the barrel stage is subsequent and persists. Separate the stricter libation-wine issue. -/

def ready (p : Person) (barrel : Nat) (now : Nat) := p=Person.akiva ∧ (barrel≤now)

theorem criterion (barrel : Nat) (now : Nat) (vat : Nat) : vat≤now ∧ ¬ready Person.akiva barrel now ↔ vat≤now ∧ now<barrel := by
  unfold ready at *
  grind

theorem consequence (barrel : Nat) (now : Nat) (vat : Nat) (h : vat≤barrel) (a : ready Person.akiva barrel now) : vat≤now := by
  unfold ready at *
  grind

end Talmud.VatStages
