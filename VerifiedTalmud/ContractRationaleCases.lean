import VerifiedTalmud.Catalog

namespace Talmud.ContractRationaleCases
open Catalog

/- SOURCE: Yevamot 85b:5–7.
MODELING: Test Hisda's proposed contrast and Yosef's replacement using the two reasons for preserving the marriage contract. Restrict to the described inducement alternatives. -/

def statusReason (torahBarrier : Prop) := torahBarrier

def inducementReason (sheInduces : Prop) := ¬sheInduces

def proposed (p : Person) (torahBarrier : Prop) (sheInduces : Prop) := p=«rav-chisda» ∧ torahBarrier ∧ sheInduces

def replacement (p : Person) (torahBarrier : Prop) (sheInduces : Prop) := p=«rav-yosef-b-chiyya» ∧ torahBarrier ∧ sheInduces

theorem sharedContrast (torahBarrier : Prop) (sheInduces : Prop) : (proposed «rav-chisda» torahBarrier sheInduces ∨ replacement «rav-yosef-b-chiyya» torahBarrier sheInduces) ↔ statusReason torahBarrier ∧ ¬inducementReason sheInduces := by
  unfold statusReason inducementReason proposed replacement at *
  grind

theorem objectionRemovesContrast (torahBarrier : Prop) (sheInduces : Prop) : torahBarrier → ¬sheInduces → statusReason torahBarrier ∧ inducementReason sheInduces ∧ ¬proposed «rav-chisda» torahBarrier sheInduces ∧ ¬replacement «rav-yosef-b-chiyya» torahBarrier sheInduces := by
  unfold statusReason inducementReason proposed replacement at *
  grind

end Talmud.ContractRationaleCases
