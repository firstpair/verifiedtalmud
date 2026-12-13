import VerifiedTalmud.Catalog

namespace Talmud.HandfulContrast
open Catalog

/- SOURCE: Shabbat 62b:16–17.
MODELING: Compare Rava’s dismissal of total neglect for any washing with a separate generous measure motivated by Hisda’s report. Full is illustrative. -/

def avoids (p : Person) (amount : Nat) := p=rava ∧ 0<amount

def generous (p : Person) (amount : Nat) (full : Nat) := p=«rav-chisda» ∧ full≤amount

theorem gap (amount : Nat) (full : Nat) : avoids rava amount ∧ ¬generous «rav-chisda» amount full ↔ 1≤amount ∧ amount<full := by
  unfold avoids generous at *
  grind

theorem coincidence (amount : Nat) (full : Nat) : full=1 → (avoids rava amount ↔ generous «rav-chisda» amount full) := by
  unfold avoids generous at *
  grind

end Talmud.HandfulContrast
