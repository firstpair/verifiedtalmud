import VerifiedTalmud.Catalog

namespace Talmud.MosesExamination
open Catalog

/- SOURCE: Zevachim 102a:3.
MODELING: The special enumeration is a necessary additional condition. Only the restriction, not broader priesthood, is settled here. -/

def barred (p : Person) (priest : Prop) (listed : Prop) := p=«moses» ∧ ¬(priest ∧ listed)

theorem statusInvisible (listed : Prop) : ¬listed → (barred «moses» True listed ↔ barred «moses» False listed) := by
  unfold barred at *
  grind

theorem missingPremise (listed : Prop) : (∀ b : Prop, barred «moses» b listed → ¬b) ↔ listed := by
  unfold barred at *
  constructor
  · intro h
    specialize h True
    grind
  · grind

end Talmud.MosesExamination
