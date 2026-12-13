import VerifiedTalmud.Catalog

namespace Talmud.SpousalGifts
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:1:5–6.
MODELING: Distinguish the enabling criterion for dedication without the wife’s knowledge from Judah’s account of the husband’s responsibility for her obligations. Compare only during marriage, then test divorce for Judah. Do not equate liability with authorization. -/

def dedicate (p : Person) (enables : Prop) := p = «rabbi-ila-jerusalem» ∧ enables
def owed (p : Person) (married obligation : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ married ∧ obligation

theorem gap (e o : Prop) :
    (owed «rabbi-yehudah-b-ilai» True o ∧ ¬dedicate «rabbi-ila-jerusalem» e) ↔ o ∧ ¬e := by
  simp [owed,dedicate]

theorem noInference :
    ¬∃ f : Prop → Prop, ∀ e, f (owed «rabbi-yehudah-b-ilai» True True) ↔
      dedicate «rabbi-ila-jerusalem» e := by
  rintro ⟨f,h⟩
  have a := h True
  have b := h False
  simp [dedicate] at a b
  contradiction

theorem change (o : Prop) :
    (owed «rabbi-yehudah-b-ilai» True o ↔ owed «rabbi-yehudah-b-ilai» False o) ↔ ¬o := by
  simp [owed]

end Talmud.SpousalGifts
