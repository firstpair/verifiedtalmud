import VerifiedTalmud.Catalog

namespace Talmud.QualifiedBaraita
open Catalog

/- SOURCE: Shabbat 121b:5.
MODELING: Yirmeyah questions textual soundness. Yosef limits the relevant agreement to pursuit. Model the concession in that case without extending it to all circumstances. -/

def answer (p : Person) (sound : Prop) (pursuit : Prop) (agreement : Prop) := p=«rav-yosef-b-chiyya» ∧ (sound ∧ pursuit → agreement)

theorem conflictDiagnostic (sound : Prop) (pursuit : Prop) (agreement : Prop) : answer «rav-yosef-b-chiyya» sound pursuit agreement → ¬agreement → ¬sound ∨ ¬pursuit := by
  unfold answer at *
  grind

theorem textualDoubtUnnecessary (pursuit : Prop) : ¬pursuit → answer «rav-yosef-b-chiyya» True pursuit False ∧ answer «rav-yosef-b-chiyya» False pursuit False := by
  unfold answer at *
  grind

end Talmud.QualifiedBaraita
