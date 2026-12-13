import VerifiedTalmud.Catalog

namespace Talmud.MutableEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 16:3:4.
MODELING: Compare the suggested analogy from returning a lost object with an additional stability condition for testimony. Treat the changing marks as a reason that analogy can fail. -/

def analogy (bodyMark : Prop) (garmentMark : Prop) := bodyMark ∨ garmentMark

def restriction (bodyMark : Prop) (garmentMark : Prop) (stable : Prop) (accepted : Prop) := accepted → (bodyMark ∨ garmentMark) ∧ stable

theorem bothMarksInsufficient (bodyMark : Prop) (garmentMark : Prop) (stable : Prop) (accepted : Prop) : bodyMark → garmentMark → ¬stable → restriction bodyMark garmentMark stable accepted → analogy bodyMark garmentMark ∧ ¬accepted := by
  unfold analogy restriction at *
  grind

theorem singleSourceInference (bodyMark : Prop) (garmentMark : Prop) (stable : Prop) (accepted : Prop) : restriction bodyMark garmentMark stable accepted → accepted → ¬garmentMark → bodyMark ∧ stable := by
  unfold restriction at *
  grind

end Talmud.MutableEvidence
