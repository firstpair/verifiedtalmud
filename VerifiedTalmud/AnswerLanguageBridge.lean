import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 44b:13. Rabbi Abbahu transfers the Levites’ language requirement through the shared formula of answering.
MODEL: Test whether a candidate language can be allowed for the rite when analogy and the Levites’ restriction are taken as rules.
-/
namespace Talmud.AnswerLanguageBridge
open Catalog

def test (v : Person) (a h l r : Prop) := v=«rabbi-abahu» ∧ ((a → (l ↔ r)) ∧ (l → h))

theorem criterion (a h r : Prop) :
    (∃ l, test «rabbi-abahu» a h l r) ↔ (a ∧ r → h) := by
  simp [test]
  constructor
  · grind
  · intro t
    exact ⟨a ∧ r, by grind⟩

theorem boundary (h l r : Prop) (q : test «rabbi-abahu» True h l r) (n : ¬h) :
    ¬l ∧ ¬r ∧ test «rabbi-abahu» False h l True := by
  simp [test] at * <;> grind

end Talmud.AnswerLanguageBridge
