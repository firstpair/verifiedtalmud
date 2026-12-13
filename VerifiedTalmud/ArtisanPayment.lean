import VerifiedTalmud.Catalog
/-! Jerusalem Shekalim 4:4:1–2. Track the intermediate payment
in Ben Azzai’s proposed sequence. Abstract away changes in valuation.
A coin reserve is available before the redemption and is not counted twice. -/
namespace Talmud.ArtisanPayment
open Catalog

inductive Step where | work | coins deriving DecidableEq
open Step
def valid (p : Person) (s : Step) (cost funds : Nat) :=
  p = «shimon-b-azzai» ∧ s = coins ∧ cost ≤ funds
theorem noLabor (cost funds : Nat) : ¬valid «shimon-b-azzai» work cost funds := by simp [valid]
theorem shortfall (c f d : Nat) : valid «shimon-b-azzai» coins c (f+d) ↔ c-f ≤ d := by
  simp [valid]
  omega
theorem conserved (c f : Nat) (h : valid «shimon-b-azzai» coins c f) : f-c+c=f := by
  unfold valid at h
  omega
def incense (house : Person) (value wage : Nat) := house = «eutinos» ∧ value = wage
theorem exact (c f w : Nat) (a : incense «eutinos» c w) (b : valid «shimon-b-azzai» coins c f) :
    f-c+w=f := by rw [← a.2]; exact conserved _ _ b

end Talmud.ArtisanPayment
