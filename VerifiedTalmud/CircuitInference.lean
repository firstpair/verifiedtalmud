import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 59a:1-3. One explanation contrasts walking with a hand circuit. Another proposes different rules for deriving hand from foot.
MODEL: Use the English identifications. Treat Rabbi Eliezer’s distinctive stationary position as evidence against the first tanna standing still.
-/
namespace Talmud.CircuitInference
open Catalog

def test (v : Person) (hand bridge : Prop) := (v=«rabbi-yose-hagelili» ∧ (¬hand ∨ bridge)) ∨ (v=«rabbi-akiva» ∧ hand ∧ ¬bridge)

theorem reconstruction (b : Prop) :
    test «rabbi-yose-hagelili» True b ↔ ¬test «rabbi-akiva» True b := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

theorem insufficiency (h : Prop) :
    (∀ b, test «rabbi-yose-hagelili» h b) ↔ ¬h := by
  constructor
  · intro q; have k:=q False; simpa [test,«rabbi-yose-hagelili»,«rabbi-akiva»] using k
  · intro p b; exact Or.inl ⟨rfl,Or.inl p⟩

end Talmud.CircuitInference
