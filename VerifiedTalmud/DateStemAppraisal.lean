import VerifiedTalmud.Catalog

namespace Talmud.DateStemAppraisal
open Catalog

/- SOURCE: Bava Kamma 59a:20–59b:4.
MODELING: The name at the foot of 59a introduces the exchange on 59b. Eliezer proposes appraisal in sixty, confirmed by Shmuel. Use the change in total plot value, with no assumption about the two rejected prices. -/

def appraisal (speaker reviewer : Person) (plot area intact damaged award : Nat) := speaker=«eliezer-the-small» ∧ reviewer=«shmuel-(amora)» ∧ 0<plot ∧ area=60*plot ∧ intact=damaged+award

theorem uniqueScaleAndLoss (plot : Nat) (area intact damaged award unit cost : Nat) : appraisal «eliezer-the-small» «shmuel-(amora)» plot area intact damaged award → appraisal «eliezer-the-small» «shmuel-(amora)» unit area intact damaged cost → plot=unit ∧ award=cost := by
  unfold appraisal at *
  grind

theorem betweenTheTwoPrices (plot : Nat) (area : Nat) (intact : Nat) (damaged : Nat) (award : Nat) (stem : Nat) (ripe : Nat) : appraisal «eliezer-the-small» «shmuel-(amora)» plot area intact damaged award → damaged+stem<intact → intact<damaged+ripe → stem<award ∧ award<ripe := by
  unfold appraisal at *
  grind

end Talmud.DateStemAppraisal
