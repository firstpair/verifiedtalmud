import VerifiedTalmud.Catalog

namespace Talmud.CappadocianCoin
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:11:1.
MODELING: The two flags locate marriage and divorce in Cappadocia as opposed to the Land of Israel. Treat the single explicit dissent as leaving the other combinations unchanged. -/

def localCoin (p : Option Person) (married divorced : Prop) :=
  married ∧ (divorced ∨ p=some «rabban-shimon-b-gamliel-(ii)»)

theorem gap (a b : Prop) : (localCoin (some «rabban-shimon-b-gamliel-(ii)») a b ∧ ¬localCoin none a b) ↔ a ∧ ¬b := by
  unfold localCoin at *
  grind

theorem recover (a b : Prop) : (∀ c : Prop, (localCoin none a b ↔ localCoin none a c) → (b ↔ c)) ↔ localCoin (some «rabban-shimon-b-gamliel-(ii)») a b := by
  unfold localCoin
  constructor
  · intro h; have hx := h False; have hy := h True; grind
  · grind

end Talmud.CappadocianCoin
