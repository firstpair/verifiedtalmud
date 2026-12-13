import VerifiedTalmud.Catalog

namespace Talmud.SettlementChoice
open Catalog

/- SOURCE: Bava Kamma 7b:9.
MODELING: Aha son of Ika’s proposed analogy to the settlement switches valuation dates for the alternative grade. Compare how many whole units two valuations cover at a fixed claim. -/

def affordable (p : Person) (claim : Nat) (quote : Nat) := p=«rav-aha-b-rav-iqa» ∧ (quote≤claim)

theorem criterion (claim : Nat) (quote : Nat) (later : Nat) : affordable «rav-aha-b-rav-iqa» claim quote ∧ ¬affordable «rav-aha-b-rav-iqa» claim later ↔ quote≤claim ∧ claim<later := by
  unfold affordable at *
  grind

theorem consequence (claim : Nat) (quote : Nat) : ¬affordable «rav-aha-b-rav-iqa» claim quote ∧ affordable «rav-aha-b-rav-iqa» (claim+1) quote ↔ claim+1=quote := by
  unfold affordable at *
  grind

end Talmud.SettlementChoice
