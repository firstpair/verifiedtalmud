import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 6:4:5. Rabbi Haggai reports relief upon permission while Rabbi Hiyya bar Abba tells of thirst recurring after delay.
MODEL: Represent observations as a relation between permission and subsequent reported relief. The stories supply two observations but no universal rule. Test whether a deterministic relation is needed to infer the outcomes of future episodes. No medical or causal generalization.
-/
namespace Talmud.PermissionNarrativeLimits
open Catalog

def test (v w : Person) (obs : Prop → Prop → Prop) := v=«rabbi-haggai» ∧ w=«rabbi-chiyya-b-abba» ∧ obs True True ∧ obs False False

theorem criterion (obs : Prop → Prop → Prop) (h : test «rabbi-haggai» «rabbi-chiyya-b-abba» obs) (det : ∀ p a b, obs p a → obs p b → (a ↔ b)) (p q : Prop) (k : obs p q) :
    (p ↔ q) := by
  by_cases e : p
  · have u : p=True := propext (iff_true_intro e)
    rw [u] at k ⊢
    exact det True True q h.2.2.1 k
  · have u : p=False := propext (iff_false_intro e)
    rw [u] at k ⊢
    exact det False False q h.2.2.2 k

theorem boundary :
    ∃ obs : Prop → Prop → Prop, test «rabbi-haggai» «rabbi-chiyya-b-abba» obs ∧ obs True False ∧ obs False True := by
  exact ⟨fun _ _ => True, ⟨rfl, rfl, trivial, trivial⟩, trivial, trivial⟩

end Talmud.PermissionNarrativeLimits
