import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 9:1:6. Hezekiah's leap month was disapproved. In 9:1:4 an untimely intercalation is distinguished from its motivation.
MODEL: do not infer that impurity is never sufficient from one case in Nisan. Test only Adar versus Nisan and the two proposed policies.
-/
namespace Talmud.IntercalationEvidence
open Catalog

def reportedMonth (king : Person) (adar : Prop) :=
  king = «hezekiah» ∧ ¬adar

def valid (acceptsImpurity adar independent : Prop) :=
  adar ∧ (acceptsImpurity ∨ independent)

theorem underdetermined (a i : Prop) (e : reportedMonth «hezekiah» a) :
    ¬valid True a i ∧ ¬valid False a i := by
  unfold reportedMonth at e
  unfold valid
  grind

theorem informative (a i : Prop) :
    ¬(valid True a i ↔ valid False a i) ↔ a ∧ ¬i := by
  simp [valid]

theorem noClassifier :
    ¬ ∃ f : Prop → Prop, ∀ policy a, reportedMonth «hezekiah» a →
      (f (valid policy a False) ↔ policy) := by
  rintro ⟨f,h⟩
  have a := h True False ⟨rfl,by simp⟩
  have b := h False False ⟨rfl,by simp⟩
  simp [valid] at a b
  exact b a

end Talmud.IntercalationEvidence
