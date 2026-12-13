import VerifiedTalmud.Catalog

namespace Talmud.SacrificeParticle
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 1:4:1–2.
MODELING: Follow the explicit initial contrast among bare, definite and comparative forms. The closing Hebrew comparisons appear reversed relative to their attached verdicts. Do not emend those lines. -/

def restricted (p : Person) (bare comparison : Prop) :=
 comparison ∨ (bare ∧ p≠«rabbi-yehudah-b-ilai»)

theorem gap (b c : Prop) : (b ∨ c) ∧ ¬restricted «rabbi-yehudah-b-ilai» b c ↔ b ∧ ¬c := by
  unfold restricted at *
  grind

theorem same (a b c d : Prop) : (restricted «rabbi-yehudah-b-ilai» a b ↔ restricted «rabbi-yehudah-b-ilai» c d) ↔ (b ↔ d) := by
  unfold restricted at *
  grind

end Talmud.SacrificeParticle
