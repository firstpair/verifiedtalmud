import VerifiedTalmud.Catalog

namespace Talmud.NearbyPalms
open Catalog

/- SOURCE: Pesachim 56a:4.
MODELING: Use Yehuda's account with a closed four-cubit radius and the ingredient age strictly below forty days. Study the reach and age restrictions separately, without inferring that other accounts share them. -/

def rangeRule (p : Person) (distance : Nat) := p=«rav-yehudah-b-yechezkel» ∧ distance≤4

def fresh (p : Person) (age : Nat) := p=«rav-yehudah-b-yechezkel» ∧ age<40

theorem leavingTheRadius (distance : Nat) (increment : Nat) : rangeRule «rav-yehudah-b-yechezkel» distance → (¬rangeRule «rav-yehudah-b-yechezkel» (distance+increment) ↔ 4-distance<increment) := by
  unfold rangeRule at *
  grind

theorem ageEndpoint (age : Nat) (increment : Nat) : fresh «rav-yehudah-b-yechezkel» age → (¬fresh «rav-yehudah-b-yechezkel» (age+increment) ↔ 40-age≤increment) := by
  unfold fresh at *
  grind

end Talmud.NearbyPalms
