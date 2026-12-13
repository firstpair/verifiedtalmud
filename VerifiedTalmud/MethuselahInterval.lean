import VerifiedTalmud.Catalog

namespace Talmud.MethuselahInterval
open Catalog

/- SOURCE: Sanhedrin 108b:4–5.
MODELING: In Rav’s reading identify the additional seven days with the mourning interval for Methuselah. Compare a hypothetical additive reading, without stacking the alternative expositions. -/

def mourning (p : Person) (beginning : Nat) (flood : Nat) (interval : Nat) := p=«metushelach» ∧ interval=7 ∧ flood=beginning+interval

theorem noDoubling (beginning : Nat) (flood : Nat) (interval : Nat) : mourning «metushelach» beginning flood interval → flood<beginning+interval+7 := by
  unfold mourning at *
  grind

theorem uniqueStart (beginning : Nat) (flood : Nat) (interval : Nat) (other : Nat) : mourning «metushelach» beginning flood interval → mourning «metushelach» other flood interval → beginning=other := by
  unfold mourning at *
  grind

end Talmud.MethuselahInterval
