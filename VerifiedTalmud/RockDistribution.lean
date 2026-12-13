import VerifiedTalmud.Catalog

namespace Talmud.RockDistribution
open Catalog

/- SOURCE: Bava Batra 103a:9–10.
MODELING: Use Hiyya bar Abba’s unresolved split. Small and big measure field portions, dense and sparse count assigned rocks there. Compare majority by area and by rock count without deciding inclusion. -/

def splitCase (p : Person) (small : Nat) (big : Nat) (dense : Nat) (sparse : Nat) := p=«rabbi-chiyya-b-abba» ∧ small<big ∧ sparse<dense

theorem crossedMajorities (small : Nat) (big : Nat) (dense : Nat) (sparse : Nat) : splitCase «rabbi-chiyya-b-abba» small big dense sparse → 2*dense>dense+sparse ∧ 2*small<small+big := by
  unfold splitCase at *
  grind

theorem tiesExcluded (small : Nat) (big : Nat) (dense : Nat) (sparse : Nat) : 2*dense=dense+sparse ∨ 2*small=small+big → ¬splitCase «rabbi-chiyya-b-abba» small big dense sparse := by
  unfold splitCase at *
  grind

end Talmud.RockDistribution
