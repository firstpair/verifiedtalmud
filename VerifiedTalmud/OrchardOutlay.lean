import VerifiedTalmud.Catalog

namespace Talmud.OrchardOutlay
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 8:8:1–2.
MODELING: Hiyya bar Ashi’s basket is sufficient to establish consumption. Count complete basket units alone, with zero modeling no consumption. Assume established outlay and oath in the Mishnah’s simple case. Exclude Assi’s contested adjustments. -/

def recovers (p : Person) (first : Nat) (later : Nat) := p=«rav-chiya-b-ashi» ∧ (first+later=0)

theorem criterion (first : Nat) (later : Nat) : recovers «rav-chiya-b-ashi» first later ∧ ¬recovers «rav-chiya-b-ashi» first (later+1) ↔ first=0 ∧ later=0 := by
  unfold recovers at *
  grind

theorem consequence (first : Nat) (later : Nat) (d : Nat) : recovers «rav-chiya-b-ashi» (first+d) later ↔ recovers «rav-chiya-b-ashi» first (later+d) := by
  unfold recovers at *
  grind

end Talmud.OrchardOutlay
