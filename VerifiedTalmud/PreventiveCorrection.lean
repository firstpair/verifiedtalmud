import VerifiedTalmud.Catalog

namespace Talmud.PreventiveCorrection
open Catalog

/- SOURCE: Ketubot 72a:16–18.
MODELING: The Gemara distinguishes the transmission about correcting missed challah from the one about vows. Model the suggested implication between endorsements independently of the sages’ objection to both. -/

def profile (p : Person) (vows bread : Prop) :=
 (p=«rabbi-meir» ∧ vows ∧ ¬bread) ∨ (p=«rabbi-yehudah-b-ilai» ∧ vows ∧ bread)

theorem forward (v b : Prop) (k : profile «rabbi-yehudah-b-ilai» v b ∨ profile «rabbi-meir» v b) : b → v := by
  unfold profile at *
  grind

theorem reverseFails (v b : Prop) : profile «rabbi-meir» v b ∧ ¬profile «rabbi-yehudah-b-ilai» v b ↔ v ∧ ¬b := by
  have ne : «rabbi-meir»≠«rabbi-yehudah-b-ilai» := by decide
  unfold profile; grind

end Talmud.PreventiveCorrection
