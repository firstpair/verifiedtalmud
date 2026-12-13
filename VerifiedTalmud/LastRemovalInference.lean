import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 141b:10-11. The conflict over removal from a last is linked to Rabbi Eliezer’s denial of impurity susceptibility.
MODEL: For a shoe still on the last, let r select Rabbi Eliezer’s view and c completion. Treat susceptibility i and permission p as two distinct consequences of completion under the explanation offered.
-/
namespace Talmud.LastRemovalInference
open Catalog

def test (v : Person) (r c i p : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((c ↔ ¬r) ∧ (i ↔ c) ∧ (p ↔ c))

theorem criterion (r i p : Prop) :
    (∃ c : Prop, test «rabbi-eliezer-b-hyrcanus» r c i p) ↔ (i ↔ p) ∧ (p ↔ ¬r) := by
  constructor <;> intro h
  · obtain ⟨c,hc⟩ := h
    simp [test] at hc <;> grind
  · exact ⟨¬r, by simp [test] <;> grind⟩

theorem boundary (r c i p : Prop) (h : test «rabbi-eliezer-b-hyrcanus» r c i p) :
    test «rabbi-eliezer-b-hyrcanus» (¬r) (¬c) (¬i) (¬p) ∧ ¬test «rabbi-eliezer-b-hyrcanus» (¬r) (¬c) i (¬p) := by
  simp [test] at * <;> grind

end Talmud.LastRemovalInference
