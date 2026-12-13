import VerifiedTalmud.Catalog

namespace Talmud.TribalCourtReach
open Catalog

/- SOURCE: Horayot 5b:8–9.
MODELING: Rabbi Yehuda contrasts one acting tribe under its own court with all tribes under the Great Court. Count liable tribes rather than individual offerings. -/

def judgment (p : Person) (tribes : Nat) (liable : Nat) (central : Prop) := p=«rabbi-yehudah-b-ilai» ∧ 1<tribes ∧ (central → liable=tribes) ∧ (¬central → liable=1)

theorem inferringJurisdiction (tribes : Nat) (liable : Nat) (central : Prop) : judgment «rabbi-yehudah-b-ilai» tribes liable central → (central ↔ 1<liable) := by
  unfold judgment at *
  grind

theorem noIntermediateCount (tribes : Nat) (liable : Nat) (central : Prop) : judgment «rabbi-yehudah-b-ilai» tribes liable central → liable<tribes → ¬central ∧ liable=1 := by
  unfold judgment at *
  grind

end Talmud.TribalCourtReach
