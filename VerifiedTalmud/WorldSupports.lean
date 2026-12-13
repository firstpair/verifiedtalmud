import VerifiedTalmud.Catalog

namespace Talmud.WorldSupports
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 3:6:3.
MODELING: Read the two triads as sets of requirements. For the second use the explanatory directions justice implies truth and truth implies peace. Do not assume their converses or identify the two lists. -/

def supports (p : Person) (a b c : Prop) :=
  (p=«shimon-hatzaddik» ∨ p=«rabban-shimon-b-gamliel-(ii)») ∧ a ∧ b ∧ c

theorem chain (j t p : Prop) (a : j → t) (b : t → p) :
    supports «rabban-shimon-b-gamliel-(ii)» j t p ↔ j := by
  unfold supports
  grind

theorem noReverse :
    ¬∀ j t p, (j → t) → (t → p) → p → supports «rabban-shimon-b-gamliel-(ii)» j t p := by
  intro h
  have e := h False True True (by simp) id trivial
  simp [supports] at e

theorem shadow (torah work kindness : Prop) (h : torah ∧ kindness) :
    supports «shimon-hatzaddik» torah work kindness ↔ work := by
  unfold supports
  grind

end Talmud.WorldSupports
