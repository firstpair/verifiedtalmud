import VerifiedTalmud.Catalog
/-! 8b:2. QUORUM Count outsiders and participants separately at the two gatherings in Yohanan’s report. -/
namespace Talmud.WeddingAndMourning
open Catalog

def enough (p : Person) (wedding : Bool) (others involved : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ 10 ≤ others + if wedding then involved else 0

theorem contrast (n k : Nat) :
    (enough «rabbi-yochanan-b-napacha» true n k ∧ ¬enough «rabbi-yochanan-b-napacha» false n k) ↔ n < 10 ∧ 10 - n ≤ k := by
  simp [enough]; omega

theorem one (n : Nat) : (enough «rabbi-yochanan-b-napacha» true n 1 ∧ ¬enough «rabbi-yochanan-b-napacha» false n 1) ↔ n = 9 := by
  rw [contrast]; omega

theorem independent (n k l : Nat) : enough «rabbi-yochanan-b-napacha» false n k ↔ enough «rabbi-yochanan-b-napacha» false n l := by
  simp [enough]

end Talmud.WeddingAndMourning
