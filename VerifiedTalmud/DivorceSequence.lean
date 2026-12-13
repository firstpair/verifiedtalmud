import VerifiedTalmud.Catalog

namespace Talmud.DivorceSequence
open Catalog

/- SOURCE: Yevamot 30a:12–14.
MODELING: In Ashi’s inference the divorce must precede the death even when two brothers survive. Use distinct event times, making no ruling on simultaneity. -/

def divorceSequence (p : Person) (divorce : Nat) (death : Nat) := p=«rav-ashi» ∧ (divorce<death)

theorem criterion (divorce : Nat) (death : Nat) (h : divorce≠death) : ¬divorceSequence «rav-ashi» divorce death ↔ death<divorce := by
  unfold divorceSequence at *
  grind

theorem consequence (divorce : Nat) (death : Nat) (delay : Nat) : divorceSequence «rav-ashi» (divorce+delay) death ↔ delay<death-divorce := by
  unfold divorceSequence at *
  grind

end Talmud.DivorceSequence
