import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 37a:17-18. Rav Zevid reads Sumkhos’s inference as concerning reversal of established status.
MODEL: Begin with both warnings established. Model retention toward animals if animal conduct has not reversed or if warning toward humans still persists. Compare with reversal assessed independently.
-/
namespace Talmud.ReversalAcrossTargets
open Catalog

def test (v w : Person) (h a : Prop) := v=«rav-zevid» ∧ w=«sumkhos» ∧ (¬a ∨ ¬h)

theorem criterion (h a : Prop) :
    (test «rav-zevid» «sumkhos» h a ∧ a) ↔ ¬h ∧ a := by
  simp [test,«rav-zevid»,«sumkhos»] at * <;> grind

theorem boundary (h a : Prop) (q : test «rav-zevid» «sumkhos» h a) :
    (¬test «rav-zevid» «sumkhos» True a ↔ a ∧ ¬h) ∧ (¬test «rav-zevid» «sumkhos» h True ↔ h ∧ ¬a) := by
  simp [test,«rav-zevid»,«sumkhos»] at * <;> grind

end Talmud.ReversalAcrossTargets
