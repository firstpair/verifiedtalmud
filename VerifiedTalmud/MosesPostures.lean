import VerifiedTalmud.Catalog

namespace Talmud.MosesPostures
open Catalog

/- SOURCE: Megillah 21a:17.
MODELING: The English paragraph numbered sixteen corresponds to Hebrew seventeen after a chapter closing. Compare Rav’s learning versus review explanation for Moses with Rava’s easy versus difficult explanation. Other proposed readings remain separate. -/

def sitting (speaker subject : Person) (review hard : Prop) :=
  subject=«moses» ∧ ((speaker=rav ∧ review) ∨ (speaker=rava ∧ hard))

theorem agreement (r h : Prop) :
    (sitting rav «moses» r h ↔ sitting rava «moses» r h) ↔ (r ↔ h) := by
  have e : rav ≠ rava := by decide
  unfold sitting
  grind

theorem conflict (r h : Prop) :
    (sitting rava «moses» r h ∧ ¬sitting rav «moses» r h) ↔ h ∧ ¬r := by
  have e : rav ≠ rava := by decide
  unfold sitting
  grind

theorem independent :
    ¬∃ f : Prop → Prop, ∀ r h, f (sitting rav «moses» r h) ↔ sitting rava «moses» r h := by
  rintro ⟨f,z⟩
  have a := z False True
  have b := z False False
  have n : rav ≠ rava := by decide
  simp [sitting,n,Ne.symm n] at a b
  contradiction

end Talmud.MosesPostures
