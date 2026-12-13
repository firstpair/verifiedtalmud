import VerifiedTalmud.Gittin
import VerifiedTalmud.Catalog

namespace Talmud.RevocationNotice
open Catalog Gittin

/- SOURCE: Jerusalem Talmud Gittin 4:1:1–2.
MODELING: Yohanan’s general verbal cancellation is distinguished from a stricter reading of this case. Compare a timely declaration with the additional witness threshold described in the paragraph for an agent sent to cancel. Do not attribute that threshold to Yohanan himself. -/

def verbal (p : Person) (say deliver : Nat) := p = «rabbi-yochanan-b-napacha» ∧ say < deliver
def formal (p : Person) (say deliver n : Nat) :=
  verbal p say deliver ∧ witnesses true n

theorem witnessAdvantage (s d n : Nat) :
    (formal «rabbi-yochanan-b-napacha» s d n ∧ ¬ witnesses false n)
      ↔ s < d ∧ n = 1 := by
  unfold formal verbal
  have := witness_gap n
  grind

theorem declarationOnly (s d n : Nat) :
    (verbal «rabbi-yochanan-b-napacha» s d ∧ ¬formal «rabbi-yochanan-b-napacha» s d n)
    ↔ s < d ∧ n = 0 := by
  simp [formal,verbal,witnesses]
  <;> grind

theorem delay (s d n k : Nat) (h : formal «rabbi-yochanan-b-napacha» s d n) :
    ¬formal «rabbi-yochanan-b-napacha» (s+k) d n ↔ d-s ≤ k := by
  unfold formal verbal at *
  grind

end Talmud.RevocationNotice
