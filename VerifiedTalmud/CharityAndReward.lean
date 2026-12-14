import VerifiedTalmud.Catalog

namespace Talmud.CharityAndReward
open Catalog

/- SOURCE: Bava Kamma 16b:23.
MODELING: Model only the necessary conditions implicit in Rava’s homiletic account of Jeremiah’s prayer. Do not assert that every otherwise worthy donation is rewarded. -/

def account (reader speaker : Person) (g w r : Prop) := reader=rava ∧ speaker=«jeremiah» ∧ (r → g ∧ w)

theorem failureDespiteGiving (gave : Prop) (worthy : Prop) (reward : Prop) : account rava «jeremiah» gave worthy reward → gave → ¬worthy → ¬(gave → reward) := by
  unfold account at *
  grind

theorem noRetrospectiveAccusation  : account rava «jeremiah» True False False ∧ account rava «jeremiah» True True False := by
  unfold account at *
  grind

end Talmud.CharityAndReward
