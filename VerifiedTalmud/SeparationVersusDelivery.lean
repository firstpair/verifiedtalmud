import VerifiedTalmud.Catalog

namespace Talmud.SeparationVersusDelivery
open Catalog

/- SOURCE: Bekhorot 11b:6.
MODELING: Represent the contrast in the English completion of the demai clause. Both require separation. Immediate transfer is required on the certain-exchange reading but not on Shimon's doubtful one. -/

def first (certain : Prop) (separate : Prop) (deliver : Prop) := certain ∧ separate ∧ deliver

def second (p : Person) (certain : Prop) (separate : Prop) (deliver : Prop) := p=«shimon-bar-yochai» ∧ ¬certain ∧ separate ∧ ¬deliver

theorem evidentiaryDistinction (certain : Prop) (separate : Prop) (deliver : Prop) : first certain separate deliver ∨ second «shimon-bar-yochai» certain separate deliver → separate ∧ (deliver ↔ certain) := by
  unfold first second at *
  grind

theorem whatCannotBeInferred (certain : Prop) (separate : Prop) (deliver : Prop) : first certain separate deliver ∨ second «shimon-bar-yochai» certain separate deliver → (deliver → separate) ∧ (¬(separate → deliver) ↔ second «shimon-bar-yochai» certain separate deliver) := by
  unfold first second at *
  grind

end Talmud.SeparationVersusDelivery
