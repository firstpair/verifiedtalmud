import VerifiedTalmud.Catalog

namespace Talmud.ExactCloth
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 2:3:5.
MODELING: Yose son of Abun’s proposed exact three-by-three case. Test loss of a strip from width against the assumed minimum in both dimensions. -/

def qualifies (width : Nat) (height : Nat) := 3≤width ∧ 3≤height

def exactCase (p : Person) (width : Nat) (height : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ width=3 ∧ height=3

theorem anyLoss (width : Nat) (height : Nat) (loss : Nat) : exactCase «rebbi-yose-b-rebbu-abun» width height → (¬qualifies (width-loss) height ↔ 0<loss) := by
  unfold qualifies exactCase at *
  grind

theorem whyExactnessMatters (width : Nat) (height : Nat) : exactCase «rebbi-yose-b-rebbu-abun» width height → ¬qualifies (width-1) height ∧ qualifies (width+1-1) height := by
  unfold qualifies exactCase at *
  grind

end Talmud.ExactCloth
