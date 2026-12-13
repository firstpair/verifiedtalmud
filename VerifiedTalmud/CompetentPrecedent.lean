import VerifiedTalmud.Catalog

namespace Talmud.CompetentPrecedent
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:2:1.
MODELING: Isolate the final court-competence objection to an inference from a reported event. No assignment to a particular generation of Eleazar son of Zadok. -/

def simple (observed : Prop) (authority : Prop) := observed → authority

def guarded (observed : Prop) (competent : Prop) (authority : Prop) := observed ∧ competent → authority

theorem counterexample (observed : Prop) (competent : Prop) (authority : Prop) : observed → ¬competent → (guarded observed competent authority ∧ ¬simple observed authority ↔ ¬authority) := by
  unfold simple guarded at *
  grind

theorem evidentiaryNeed (observed : Prop) (competent : Prop) (authority : Prop) : guarded observed competent authority → observed → ¬authority → ¬competent := by
  unfold guarded at *
  grind

end Talmud.CompetentPrecedent
