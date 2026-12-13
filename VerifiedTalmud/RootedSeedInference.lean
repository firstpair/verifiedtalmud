import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 76a:3. Rabbi Eliezer argues from removal of impurity on planting to prevention for rooted seeds.
MODEL: Encode the proposed order of strength as an implication and compare the competing theory of transient impurity.
-/
namespace Talmud.RootedSeedInference
open Catalog

def test (v : Person) (clears prevents transient : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (clears → prevents) ∧ (prevents → ¬transient)

theorem criterion (c p t : Prop) (h : test «rabbi-eliezer-b-hyrcanus» c p t) :
    (c → ¬t) ∧ (t → ¬c) := by
  simp [test] at * <;> grind

theorem boundary (c t : Prop) :
    (∃ p : Prop, test «rabbi-eliezer-b-hyrcanus» c p t) ↔ ¬(c ∧ t) := by
  constructor
  · rintro ⟨p,h⟩
    exact fun k => (criterion c p t h).1 k.1 k.2
  · intro h
    exact ⟨c,by simp [test] at * <;> grind⟩

end Talmud.RootedSeedInference
