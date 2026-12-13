import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 136a:3-6. The possible derivation from first shearing gives way to the analogy from teruma and Rava’s reading about the butcher.
MODEL: Model two rival derivations of joint liability. Reserve the explicit phrase for Rava’s addressee rule only when the joint-owner conclusion has independent support. Assume a single explanatory use for the phrase.
-/
namespace Talmud.PriestGiftAnalogy
open Catalog

def test (v : Person) (t e p : Prop) := v=«rava» ∧ (p ∧ (t ∨ e) ∧ ¬e)

theorem criterion (t e : Prop) :
    test «rava» t e True ↔ t ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (t p : Prop) :
    (∃ e : Prop, test «rava» t e p) ↔ t ∧ p := by
  constructor
  · rintro ⟨e,h⟩
    simp [test] at h
    grind
  · exact fun h => ⟨False,rfl,h.2,Or.inl h.1,id⟩

end Talmud.PriestGiftAnalogy
