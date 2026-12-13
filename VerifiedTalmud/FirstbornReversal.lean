import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 69b:11-16. Retroactive status and prospective status yield opposite outcomes in the sale and alternative-route examples.
MODEL: A true case flag denotes the sale. Only the two numerical configurations reported are included.
-/
namespace Talmud.FirstbornReversal
open Catalog

def test (v : Person) (sale : Prop) := (v=«rav-huna» ∧ sale) ∨ (v=«rabbah-b-nachmani» ∧ ¬sale)

theorem noDominance (s : Prop) :
    (test «rav-huna» s ↔ ¬test «rabbah-b-nachmani» s) ∧ (test «rav-huna» s ↔ test «rabbah-b-nachmani» (¬s)) := by
  simp [test,«rav-huna»,«rabbah-b-nachmani»] at * <;> grind

theorem necessary :
    ¬(∀ s, test «rav-huna» s → test «rabbah-b-nachmani» s) ∧ ¬(∀ s, test «rabbah-b-nachmani» s → test «rav-huna» s) := by
  constructor
  · intro h; have p:=h True; simp [test,«rav-huna»,«rabbah-b-nachmani»] at p
  · intro h; have p:=h False; simp [test,«rav-huna»,«rabbah-b-nachmani»] at p

end Talmud.FirstbornReversal
