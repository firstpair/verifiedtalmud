import VerifiedTalmud.Catalog

namespace Talmud.SeparateHandful
open Catalog

/- SOURCE: Menachot 72b:19–20.
MODELING: Use a closed quantity model of Rabbi Shimon's priestly sinner case. Separate the handful from the remainder but assign both to the altar. Compare the ordinary destination of the remainder. -/

def special (p : Person) (handful : Nat) (remainder : Nat) (total : Nat) (altar : Nat) (priests : Nat) := p=«shimon-bar-yochai» ∧ total=handful+remainder ∧ altar=handful+remainder ∧ total=altar+priests

def ordinary (handful : Nat) (remainder : Nat) (altar : Nat) (priests : Nat) := altar=handful ∧ priests=remainder

theorem noPrivateBalance (handful : Nat) (remainder : Nat) (total : Nat) (altar : Nat) (priests : Nat) : special «shimon-bar-yochai» handful remainder total altar priests → altar=total ∧ priests=0 := by
  unfold special at *
  grind

theorem distinctDestinations (handful : Nat) (remainder : Nat) (total : Nat) (altar : Nat) (priests : Nat) : special «shimon-bar-yochai» handful remainder total altar priests → (ordinary handful remainder altar priests ↔ remainder=0) := by
  unfold special ordinary at *
  grind

end Talmud.SeparateHandful
