import VerifiedTalmud.Catalog

namespace Talmud.LadderGrooves
open Catalog

/- SOURCE: Eruvin 78b:1–2.
MODELING: Use the question and answer attributed to Rabbah by the English witness, continuing the exchange at 78a. Assume adequate width and a wall of at least ten handbreadths. Compare supplementing an existing ladder with an entirely carved ascent. -/

def enough (p : Person) (ladder : Bool) (wall carved : Nat) :=
  p=«rabbah-b-nachmani» ∧ (if ladder then 10 else wall) ≤ carved

theorem gap (w c : Nat) : (enough «rabbah-b-nachmani» true w c ∧ ¬enough «rabbah-b-nachmani» false w c) ↔ 10≤c ∧ c<w := by
  simp [enough]

theorem equalTests (w : Nat) (h : w≥10) : (∀ c, enough «rabbah-b-nachmani» true w c ↔ enough «rabbah-b-nachmani» false w c) ↔ w=10 := by
  simp [enough]
  constructor
  · intro k; specialize k 10; omega
  · intro k c; omega

end Talmud.LadderGrooves
