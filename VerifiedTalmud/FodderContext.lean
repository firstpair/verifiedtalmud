import VerifiedTalmud.Catalog

namespace Talmud.FodderContext
open Catalog

/- SOURCE: Bava Batra 36a:5–6.
MODELING: Model only whether the cited use objections defeat a claim. Yosef’s objection concerns fodder, Rava limits it locally, and Yehuda’s independent exclusion concerns orlah. Passing these tests is insufficient by itself to establish possession. -/

def survives (reading : Person) (fodder localPractice prohibited : Prop) :=
  ¬prohibited ∧ (¬fodder ∨ (reading=rava ∧ localPractice))

theorem difference (f l o : Prop) : (survives rava f l o ∧ ¬survives «rav-yosef-b-chiyya» f l o) ↔ f ∧ l ∧ ¬o := by
  have h : «rav-yosef-b-chiyya» ≠ rava := by decide
  unfold survives; grind

theorem inferUse (f o : Prop) : (survives rava f True o ∧ ¬survives rava f False o) ↔ f ∧ ¬o := by
  unfold survives at *
  grind

end Talmud.FodderContext
