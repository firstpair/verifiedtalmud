import VerifiedTalmud.Catalog

namespace Talmud.CorrectingOneLetter
open Catalog

/- SOURCE: Menachot 30a:10.
MODELING: Chain Rav Sheshet's writing credit for correction with Rav's Sinai comparison conditionally on treating credited writing like original writing for the comparison. -/

def correction (p : Person) (corrections : Nat) (credited : Prop) := p=«rav-sheshet» ∧ (0<corrections → credited)

def analogy (p : Person) (wrote : Prop) (sinai : Prop) := p=rav ∧ (wrote → sinai)

def bridge (wrote : Prop) (credited : Prop) := credited → wrote

theorem transitiveComparison (corrections : Nat) (wrote : Prop) (credited : Prop) (sinai : Prop) : correction «rav-sheshet» corrections credited → analogy rav wrote sinai → bridge wrote credited → 0<corrections → sinai := by
  unfold correction analogy bridge at *
  grind

theorem identifyingTheGap (corrections : Nat) (wrote : Prop) (credited : Prop) (sinai : Prop) : correction «rav-sheshet» corrections credited → analogy rav wrote sinai → 0<corrections → ¬sinai → credited ∧ ¬wrote ∧ ¬bridge wrote credited := by
  unfold correction analogy bridge at *
  grind

end Talmud.CorrectingOneLetter
