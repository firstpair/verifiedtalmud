import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 38b:3-6. Rav cites four elders. The answer excludes Rebbi because he transmitted the ruling without accepting it.
MODEL: Test transmission against personal assent. The alternative lists of four elders are not merged.
-/
namespace Talmud.TeachingAndAssent
open Catalog

def report (teaches agrees : Person → Prop) :=
  teaches «rabi» ∧ ¬agrees «rabi»

theorem failure (t a : Person → Prop) (h : t «rabi» ∧ ¬a «rabi») :
    ¬∀ x, t x → a x := by
  intro k; exact h.2 (k _ h.1)

theorem separation (t a : Person → Prop) (p : Person) (h : report t a) (k : a p) :
    p≠«rabi» ∧ ¬(∀ x, t x ↔ a x) := by
  constructor
  · intro e; subst p; exact h.2 k
  · intro e; exact failure t a h (fun z => (e z).mp)

end Talmud.TeachingAndAssent
