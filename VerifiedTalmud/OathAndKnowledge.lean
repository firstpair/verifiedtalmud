import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:5:3. Rabbi Jonah limits the warning to falsehood. The competing view includes truth and the narrative turns on hidden coins.
MODEL: Distinguish the speaker’s denial of knowledge from a denial that the coins are present. Assume knowledge of presence is factive.
-/
namespace Talmud.OathAndKnowledge
open Catalog

def test (v : Person) (present knows : Prop) := v=«rabbi-yonah» ∧ present ∧ knows

theorem ambiguity :
    ¬∃ infer : Prop → Prop, ∀ p k : Prop, (k → p) → (infer p ↔ test «rabbi-yonah» p k) := by
  rintro ⟨f,h⟩; have a:=h True True (fun _ => trivial); have b:=h True False (fun _ => trivial); simp [test] at a b; contradiction

theorem distinguish (p k : Prop) (h : k → p) :
    (p ∧ ¬test «rabbi-yonah» p k ↔ p ∧ ¬k) ∧ (test «rabbi-yonah» p k ↔ k) := by
  simp [test] at * <;> grind

end Talmud.OathAndKnowledge
