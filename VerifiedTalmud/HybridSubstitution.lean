import VerifiedTalmud.Catalog

namespace Talmud.HybridSubstitution
open Catalog

/- SOURCE: Temurah 13b:12–14.
MODELING: Identify the hypothetical position needed to reopen Avin's dilemma. A surplus ban settles the matter before repetition is tested. -/

def shimon (p : Person) (repeatBan : Prop) (surplusBan : Prop) := p=«shimon-bar-yochai» ∧ repeatBan ∧ surplusBan

def hybrid (repeatBan : Prop) (surplusBan : Prop) := repeatBan ∧ ¬surplusBan

theorem noPureAttribution (repeatBan : Prop) (surplusBan : Prop) : hybrid repeatBan surplusBan → ¬shimon «shimon-bar-yochai» repeatBan surplusBan ∧ repeatBan := by
  unfold shimon hybrid at *
  grind

theorem exactlyOnePremiseChanges (repeatBan : Prop) (surplusBan : Prop) : shimon «shimon-bar-yochai» repeatBan surplusBan → hybrid repeatBan (¬surplusBan) ∧ ¬hybrid (¬repeatBan) surplusBan := by
  unfold shimon hybrid at *
  grind

end Talmud.HybridSubstitution
