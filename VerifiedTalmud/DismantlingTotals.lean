import VerifiedTalmud.Catalog

namespace Talmud.DismantlingTotals
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 1:1:13.
MODELING: Compare the two totals under each account, keeping the alternative eighth-day assumption separate. Use Hiyya bar Joseph's figures without merging the earlier bar Yose spelling. -/

def yohanan (p : Person) (erect : Nat) (takeDown : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (erect=7 ∨ erect=14) ∧ takeDown+1=erect

def hiyya (erect : Nat) (takeDown : Nat) := (erect=14 ∨ erect=21) ∧ takeDown+1=erect

theorem ambiguousRecord (erect : Nat) (takeDown : Nat) : yohanan «rabbi-yochanan-b-napacha» erect takeDown ∧ hiyya erect takeDown ↔ erect=14 ∧ takeDown=13 := by
  unfold yohanan hiyya at *
  grind

theorem pairedIncrements (erect : Nat) (takeDown : Nat) : yohanan «rabbi-yochanan-b-napacha» erect takeDown ↔ hiyya (erect+7) (takeDown+7) := by
  unfold yohanan hiyya at *
  grind

end Talmud.DismantlingTotals
