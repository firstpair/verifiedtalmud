import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 94b:5-8. Rabbi Yoḥanan dates the ordinance encouraging return. The response to an objection explains why the baraita names heirs.
MODEL: Model an inference from the monetary clause only and the alternative explanation from the identifiable item clause. No final ruling.
-/
namespace Talmud.RestitutionInference
open Catalog

def test (v : Person) (father heirs contrast : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬heirs ∧ (contrast → father)

theorem ambiguity (c : Prop) :
    test «rabbi-yochanan-b-napacha» True False c ∧ test «rabbi-yochanan-b-napacha» False False c ↔ ¬c := by
  simp [test] at * <;> grind

theorem sufficiency (c : Prop) :
    (∀ f h, test «rabbi-yochanan-b-napacha» f h c → f) ↔ c := by
  constructor
  · intro x; have k:=x False False; simpa [test] using k
  · intro h f a b; exact b.2.2 h

end Talmud.RestitutionInference
