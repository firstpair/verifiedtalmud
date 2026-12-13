import VerifiedTalmud.Catalog

namespace Talmud.WashedBefore
open Catalog

/- SOURCE: Sotah 39a:3.
MODELING: Joshua ben Levi requires prior washing for the priestly blessing. Test strict temporal order only, assuming both acts actually occur. -/

def washedBefore (p : Person) (wash : Nat) (bless : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (wash<bless)

theorem criterion (wash : Nat) (bless : Nat) : washedBefore «rabbi-yehoshua-b-levi» wash bless ∧ ¬washedBefore «rabbi-yehoshua-b-levi» (wash+1) bless ↔ bless=wash+1 := by
  unfold washedBefore at *
  grind

theorem consequence (wash : Nat) (bless : Nat) (other : Nat) : washedBefore «rabbi-yehoshua-b-levi» (min wash other) bless ↔ washedBefore «rabbi-yehoshua-b-levi» wash bless ∨ washedBefore «rabbi-yehoshua-b-levi» other bless := by
  unfold washedBefore at *
  grind

end Talmud.WashedBefore
