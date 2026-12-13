import VerifiedTalmud.Catalog

namespace Talmud.OrderedRelease
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:8:2.
MODELING: Hisda’s inference concerns priestly eligibility despite a separate order restriction. Test the conjunction of the required sequence and absence of disqualification from the specified connection. -/

def orderedRelease (p : Person) (release : Nat) (unionAt : Nat) (excluded : Prop) := p=«rav-chisda» ∧ (release<unionAt ∧ ¬excluded)

theorem criterion (release : Nat) (unionAt : Nat) (excluded : Prop) (h : ¬excluded) : ¬orderedRelease «rav-chisda» release unionAt excluded ↔ unionAt≤release := by
  unfold orderedRelease at *
  grind

theorem consequence (release : Nat) (unionAt : Nat) (excluded : Prop) (h : release≠unionAt) : (orderedRelease «rav-chisda» release unionAt excluded ↔ orderedRelease «rav-chisda» unionAt release excluded) ↔ excluded := by
  unfold orderedRelease at *
  grind

end Talmud.OrderedRelease
