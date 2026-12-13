import VerifiedTalmud.Catalog

namespace Talmud.PriestlyTravel
open Catalog
set_option autoImplicit false

/-! SOURCE the proposed extension of a decree and the reply
distinguishing the priestly prohibition. MODEL a scope test only.
Index Dosa as one of the two transmitters, without claiming an order. -/
def report (via : Person) (mayLeave : Prop) :=
  via = «rebbi-dosa-from-malhiyya» ∧ mayLeave

def travelBar (included authority independent : Prop) :=
  included ∧ (authority ∨ independent)

theorem scope (i a b : Prop) :
    report «rebbi-dosa-from-malhiyya» (¬travelBar i a b) ↔
      ¬i ∨ (¬a ∧ ¬b) := by
  unfold report travelBar
  grind

theorem objection (i a b : Prop) (permission : report «rebbi-dosa-from-malhiyya»
    (¬travelBar i a b)) (k : i) : ¬a ∧ ¬b := by
  exact ((scope _ _ _).mp permission).resolve_left (by exact fun h => h k)

theorem extension_insufficient (i : Prop) :
    report «rebbi-dosa-from-malhiyya» (¬travelBar i False False) ∧
      (travelBar i False True ↔ i) := by
  simp [report,travelBar]

theorem no_scope_only :
    ¬∃ f : Prop → Prop, ∀ included authority,
      f included ↔ travelBar included authority False := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h True False
  simp [travelBar] at a b
  exact b a

end Talmud.PriestlyTravel
