import VerifiedTalmud.Catalog

namespace Talmud.WaitingBond
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:8:2.
MODELING: Elazar’s death-before-release distinction. Compare elapsed times at death with a proposed prior halitza, excluding equality. Test only the particular impediment concerning the mother. -/

def clear (p : Person) (death : Nat) (releaseAt : Nat) := p=«rabbi-elazar-b-pedat» ∧ (death<releaseAt)

theorem criterion (death : Nat) (releaseAt : Nat) (h : death≠releaseAt) : ¬clear «rabbi-elazar-b-pedat» death releaseAt ↔ releaseAt<death := by
  unfold clear at *
  grind

theorem consequence (death : Nat) (releaseAt : Nat) (h : clear «rabbi-elazar-b-pedat» death releaseAt) (k : Nat) : clear «rabbi-elazar-b-pedat» death (releaseAt+k) := by
  unfold clear at *
  grind

end Talmud.WaitingBond
