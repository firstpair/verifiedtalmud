import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 4:1:2. Simeon son of Rabbi retains the direction his father taught earlier. Rabbi urges the reverse direction.
MODEL: compare a transfer of just one metal or both. One successful transfer suffices for the modeled exchange.
-/
namespace Talmud.CoinReversal
open Catalog

def acquired (v : Person) (silver gold : Prop) :=
  (v = «rabbi-shimon-b-rabbi» ∧ silver) ∨ (v = «rabi» ∧ gold)

theorem distinction (s g : Prop) :
    ¬(acquired «rabbi-shimon-b-rabbi» s g ↔ acquired «rabi» s g) ↔
      (s ∧ ¬g) ∨ (g ∧ ¬s) := by
  simp [acquired,«rabbi-shimon-b-rabbi»,«rabi»]
  grind

def byTime (v : Person) (silver gold now : Nat) :=
  acquired v (silver ≤ now) (gold ≤ now)

theorem disputedWindow (s g n : Nat) :
    ¬(byTime «rabbi-shimon-b-rabbi» s g n ↔ byTime «rabi» s g n) ↔
      min s g ≤ n ∧ n < max s g := by
  unfold byTime
  rw [distinction]
  omega

theorem agreement (s g : Nat) :
    (∀ n, byTime «rabbi-shimon-b-rabbi» s g n ↔ byTime «rabi» s g n) ↔ s=g := by
  constructor
  · intro h
    have k := disputedWindow s g (min s g)
    have a := h (min s g)
    have n : ¬ (min s g ≤ min s g ∧ min s g < max s g) := fun q => (k.mpr q) a
    omega
  · rintro rfl n
    simp [byTime,acquired,«rabbi-shimon-b-rabbi»,«rabi»]

end Talmud.CoinReversal
