import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 47a:19-21. Rav Pappa proposes an analogy to the Levite case and Rabbah points to loss of priestly status.
MODEL: For the case discussed compare retaining maternal standing as a necessary basis of the exemption with transferring the Levite exemption unconditionally. Preserve the distinction between support and a complete ruling.
-/
namespace Talmud.RedemptionAnalogyLimit
open Catalog

def test (v w : Person) (l p k : Prop) := v=«rav-pappa» ∧ w=«rabbah-b-nachmani» ∧ (l ∧ ¬p ∧ (k → p))

theorem criterion (l p k : Prop) (h : test «rav-pappa» «rabbah-b-nachmani» l p k) :
    ¬(l → k) ∧ ¬k := by
  simp [test,«rav-pappa»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (l k : Prop) (h : l) :
    (∃ p : Prop, test «rav-pappa» «rabbah-b-nachmani» l p k) ↔ ¬k := by
  constructor
  · rintro ⟨x,q⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨False,?_⟩
    simp [test] at * <;> grind

end Talmud.RedemptionAnalogyLimit
