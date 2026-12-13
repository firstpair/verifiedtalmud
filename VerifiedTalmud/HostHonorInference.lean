import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63b:22. Rabbi Yose argues from Egypt’s reception for its own benefit to the honor due a host of a scholar.
MODEL: Model the proposed direction of transfer conditional on comparability. Do not identify the two motives.
-/
namespace Talmud.HostHonorInference
open Catalog

def test (v : Person) (earlier comparable later : Prop) := v=«rabbi-yose-b-chalafta» ∧ (earlier ∧ comparable → later)

theorem criterion (e c l : Prop) (h : test «rabbi-yose-b-chalafta» e c l) (x : ¬l) :
    (e → ¬c) ∧ (c → ¬e) := by
  simp [test] at * <;> grind

theorem boundary (e c : Prop) :
    (∀ l : Prop, test «rabbi-yose-b-chalafta» e c l → l) ↔ e ∧ c := by
  constructor
  · intro h
    by_cases k : e ∧ c
    · exact k
    · exact False.elim (h False ⟨rfl,k⟩)
  · intro h l k
    exact k.2 h

end Talmud.HostHonorInference
