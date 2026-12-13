import VerifiedTalmud.Catalog

namespace Talmud.PerutaExclusion
open Catalog

/- SOURCE: Bava Metzia 27a:11–12.
MODELING: Use Abaye's equal practical result despite the two derivations. Restrict to failure of minimum value, allowing exact integer subunits. -/

def sages (value : Nat) (threshold : Nat) := value<threshold

def yehuda (p : Person) (value : Nat) (threshold : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ¬threshold≤value

theorem equalScope (value : Nat) (threshold : Nat) : sages value threshold ↔ yehuda «rabbi-yehudah-b-ilai» value threshold := by
  unfold sages yehuda at *
  grind

theorem endingTheExemption (value : Nat) (threshold : Nat) (extra : Nat) : yehuda «rabbi-yehudah-b-ilai» value threshold → (¬sages (value+extra) threshold ∧ ¬yehuda «rabbi-yehudah-b-ilai» (value+extra) threshold ↔ threshold-value≤extra) := by
  unfold sages yehuda at *
  grind

end Talmud.PerutaExclusion
