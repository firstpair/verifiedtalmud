import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 35a:11-12. Shmuel’s reference to stomach skin prompts an inference about its contents challenged by a Mishnah.
MODEL: Distinguish the skin prohibition from a proposed exclusivity inference which alone would imply permitted contents. Test the objection without treating the inferred exclusivity as settled.
-/
namespace Talmud.RennetInferenceScope
open Catalog

def test (v : Person) (s e p : Prop) := v=«shmuel-(amora)» ∧ (s ∧ (e → p))

theorem criterion (s e p : Prop) (h : test «shmuel-(amora)» s e p) (q : ¬p) :
    ¬e ∧ test «shmuel-(amora)» s False p := by
  simp [test] at * <;> grind

theorem boundary (s e p : Prop) (h : test «shmuel-(amora)» s e p) :
    test «shmuel-(amora)» s e (¬p) ↔ ¬e := by
  simp [test] at * <;> grind

end Talmud.RennetInferenceScope
