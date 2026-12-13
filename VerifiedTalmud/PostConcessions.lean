import VerifiedTalmud.Catalog

namespace Talmud.PostConcessions
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 2:1:4.
MODELING: Compare the preliminary proposal with the reported rejection of both concessions. A concession is directional, not agreement on every detail. -/

def proposal (p : Person) (meirAccepts : Prop) (judahAccepts : Prop) := p=«rabbi-meir» ∧ meirAccepts ∧ ¬judahAccepts

def denial (meirAccepts : Prop) (judahAccepts : Prop) := ¬meirAccepts ∧ ¬judahAccepts

theorem stableDirection (meirAccepts : Prop) (judahAccepts : Prop) : proposal «rabbi-meir» meirAccepts judahAccepts ∨ denial meirAccepts judahAccepts ↔ ¬judahAccepts := by
  unfold proposal denial at *
  grind

theorem evidenceOfAsymmetry (meirAccepts : Prop) (judahAccepts : Prop) : (proposal «rabbi-meir» meirAccepts judahAccepts ∨ denial meirAccepts judahAccepts) → (¬(meirAccepts ↔ judahAccepts) ↔ proposal «rabbi-meir» meirAccepts judahAccepts) := by
  unfold proposal denial at *
  grind

end Talmud.PostConcessions
