import VerifiedTalmud.Catalog

namespace Talmud.ConciseSpeech
open Catalog

/- SOURCE: Pesachim 3b:3–4.
MODELING: Lengths count written letters in the example. The brevity maxim comes through Rav Huna from Rav, optionally traced further to Meir. The tie preference is the anonymous discussion’s application. -/

def prefer (via teacher : Person) (fine plain : Nat) :=
  via = «rav-huna» ∧ teacher = rav ∧ fine ≤ plain

theorem reversal (a b k : Nat) :
    (prefer «rav-huna» rav a b ∧ ¬prefer «rav-huna» rav a (b-k)) ↔
    a ≤ b ∧ 0 < a ∧ b < a+k := by
  simp [prefer]
  omega

theorem actualSpelling :
    prefer «rav-huna» rav 5 5 ∧ ¬prefer «rav-huna» rav 5 4 := by
  rw [show 4 = 5-1 by decide]
  exact (reversal 5 5 1).mpr (by decide)

end Talmud.ConciseSpeech
