import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 122a:7. Rabbah bar Samuel’s report identifies an otherwise anonymous rejection of voice testimony with the school of Shammai.
MODEL: Assume the two stated school positions exhaust the possibilities and test rulings based solely on the voice.
-/
namespace Talmud.AnonymousVoiceAttribution
open Catalog

def test (v : Person) (shammaiSchool allow : Prop) := v=«rabbah-bar-shmuel» ∧ (shammaiSchool → ¬allow) ∧ (¬shammaiSchool → allow)

theorem criterion (s a : Prop) (_h : test «rabbah-bar-shmuel» s a) :
    ¬a ↔ s := by
  simp [test] at * <;> grind

theorem boundary (s t a : Prop) (_h : test «rabbah-bar-shmuel» s a) (_k : test «rabbah-bar-shmuel» t a) :
    s ↔ t := by
  simp [test] at * <;> grind

end Talmud.AnonymousVoiceAttribution
