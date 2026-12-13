import VerifiedTalmud.Catalog

namespace Talmud.RepeatedStatus
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:1:1–2.
MODELING: Separate finality from a second act of the same kind having further effect. In the maamar case the discussion describes a bar on the brothers despite lack of completion. Compare the two views on repetition separately. -/

def status (p : Person) (repeatable complete blocks : Prop) :=
 p=«rabban-gamliel» ∧ ¬repeatable ∧ ¬complete ∧ blocks
def sages (repeatable complete blocks : Prop) :=
 repeatable ∧ ¬complete ∧ blocks

theorem bothFail (r c b : Prop) (h : status «rabban-gamliel» r c b) : ¬(¬r → c) ∧ ¬(b → c) := by
  unfold status at h; grind

theorem projection (c b : Prop) : (∃ r, status «rabban-gamliel» r c b) ↔ ∃ s, sages s c b := by
  unfold status sages
  constructor
  · rintro ⟨r,h⟩; exact ⟨True,trivial,h.2.2⟩
  · rintro ⟨s,h⟩; exact ⟨False,rfl,id,h.2⟩

end Talmud.RepeatedStatus
