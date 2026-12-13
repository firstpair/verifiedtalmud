import VerifiedTalmud.Catalog

namespace Talmud.RavinGifts
open Catalog

/- SOURCE: Bava Batra 146b:2.
MODELING: Ravin’s distinction concerns return of gifts versus consumables. Compare the cases he lists only. Represent up to a third off by an interval of whole price units. This valuation gloss is separately attributed. -/

def recovered (speaker : Person) (sheWithdrew : Prop) (durable food paid : Nat) :=
  speaker = «ravin-the-elder» ∧
  ((sheWithdrew ∧ paid = durable+food) ∨ (¬ sheWithdrew ∧ paid = durable))
def appraisal (authority : Person) (cost value : Nat) :=
  authority = «rav-huna-b-r-yehoshua» ∧ value ≤ cost ∧ 3*(cost-value) ≤ cost

theorem indicates {w : Prop} {d f a : Nat}
    (h : recovered «ravin-the-elder» w d f a) (food : 0 < f) : d < a ↔ w := by
  rcases h.2 with ⟨hw,e⟩ | ⟨hw,e⟩
  · simp [hw,e,food]
  · simp [hw,e]

theorem indistinguishable (d f : Nat) :
    (∃ a, recovered «ravin-the-elder» True d f a ∧
      recovered «ravin-the-elder» False d f a) ↔ f = 0 := by
  simp [recovered]

theorem rate (c v : Nat) :
    appraisal «rav-huna-b-r-yehoshua» c v ↔ c-c/3 ≤ v ∧ v ≤ c := by
  simp only [appraisal,true_and]
  omega

theorem positive {w : Prop} {d c v a : Nat} (pos : 0 < c)
    (price : appraisal «rav-huna-b-r-yehoshua» c v)
    (h : recovered «ravin-the-elder» w d v a) :
    d < a ↔ w := by
  rw [rate] at price
  exact indicates h (by omega)

end Talmud.RavinGifts
