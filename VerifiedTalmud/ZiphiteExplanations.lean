import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 48b:18. Yoḥanan connects Ziphites with falsifying words, Elazar with geographic origin.
MODEL: Test sufficiency of proposed evidence for each gloss. Permit both properties of the same people and infer neither from the other.
-/
namespace Talmud.ZiphiteExplanations
open Catalog

def test (v : Person) (falseSpeech fromZiph : Prop) := v=«rabbi-yochanan-b-napacha» ∧ falseSpeech ∨ v=«rabbi-elazar-b-pedat» ∧ fromZiph

theorem criterion (f z : Prop) :
    (test «rabbi-yochanan-b-napacha» f z ↔ test «rabbi-elazar-b-pedat» f z) ∧ (test «rabbi-yochanan-b-napacha» f z ∨ test «rabbi-elazar-b-pedat» f z) ↔ f ∧ z := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (z : Prop) :
    (∀ f : Prop, test «rabbi-elazar-b-pedat» f z → test «rabbi-yochanan-b-napacha» f z) ↔ ¬z := by
  constructor
  · intro h
    simpa [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] using h False
  · intro h f
    simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»,h]

end Talmud.ZiphiteExplanations
