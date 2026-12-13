import VerifiedTalmud.Catalog

namespace Talmud.PairSequence
open Catalog

/- SOURCE: Pesachim 110a:7–8.
MODELING: Compare the even cup counts four, six and eight within the reported tradition. Treat the respective protective words as extending to the higher listed counts. No physical claim. -/

def concern (p : Person) (n : Nat) :=
 (p=«rav-chisda» ∧ (n=4 ∨ n=6)) ∨ (p=«rav-yosef-b-chiyya» ∧ (n=4))

theorem contrast (n : Nat) : concern «rav-chisda» n ∧ ¬concern «rav-yosef-b-chiyya» n ↔ n=6 := by
  have ne : «rav-chisda» ≠ «rav-yosef-b-chiyya» := by decide
  unfold concern; grind

theorem intersection (n : Nat) : (n=4 ∨ n=6 ∨ n=8) ∧ ¬concern «rav-chisda» n ∧ ¬concern «rav-yosef-b-chiyya» n ↔ n=8 := by
  have ne : «rav-chisda» ≠ «rav-yosef-b-chiyya» := by decide
  unfold concern; grind

end Talmud.PairSequence
