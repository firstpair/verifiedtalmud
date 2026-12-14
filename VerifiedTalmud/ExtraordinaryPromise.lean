import VerifiedTalmud.Catalog

namespace Talmud.ExtraordinaryPromise
open Catalog

/- SOURCE: Yevamot 106a:7–10.
MODELING: Restrict to the ferry comparison in Pappa's challenge. Count the ordinary wage separately from the premium. Do not award a ferry wage in the marriage case. -/

def analogy (p : Person) (fee : Nat) (promised : Nat) (due : Nat) := p=«rav-pappa» ∧ due=fee ∧ fee≤promised

theorem noPremium (fee : Nat) (promised : Nat) (due : Nat) : analogy «rav-pappa» fee promised due → (0<promised-due ↔ fee<promised) := by
  unfold analogy at *
  grind

theorem increasingTheOffer (fee : Nat) (promised : Nat) (due : Nat) : analogy «rav-pappa» fee promised due → ∀ n : Nat, analogy «rav-pappa» fee (promised+n) due ∧ (promised+n)-due=promised-due+n := by
  unfold analogy at *
  grind

end Talmud.ExtraordinaryPromise
