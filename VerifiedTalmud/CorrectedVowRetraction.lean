import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 81b:12. Rabbi Yohanan reconciles compulsion with willingness to vow correctly if informed.
MODEL: Separate the hypothetical corrected intention from current refusal. Restrict attention to this proposed resolution, not all grounds for compulsion.
-/
namespace Talmud.CorrectedVowRetraction
open Catalog

def test (v : Person) (i r a : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (i ∧ (a ↔ i ∧ r))

theorem criterion (i a : Prop) :
    test «rabbi-yochanan-b-napacha» i True a ∨ test «rabbi-yochanan-b-napacha» i False a ↔ i := by
  simp [test] at * <;> grind

theorem boundary (i r a : Prop) (q : test «rabbi-yochanan-b-napacha» i r a) :
    test «rabbi-yochanan-b-napacha» i (¬r) (¬a) ∧ ¬test «rabbi-yochanan-b-napacha» (¬i) r a := by
  simp [test] at * <;> grind

end Talmud.CorrectedVowRetraction
