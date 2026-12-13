import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 38a:12. Samuel explains why owner renunciation emancipates without a separate document.
MODEL: Formalize loss of authority after renunciation and the requirement of authority for continuing servitude. Leave other paths to freedom open and model the document as an independent possible event.
-/
namespace Talmud.RenunciationWithoutInstrument
open Catalog

def test (v : Person) (r a s : Prop) := v=«shmuel-(amora)» ∧ ((r → ¬a) ∧ (s → a))

theorem criterion (r a s : Prop) (h : test «shmuel-(amora)» r a s) (q : r) :
    ¬s ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (r a s : Prop) (h : test «shmuel-(amora)» r a s) (q : ¬a) :
    test «shmuel-(amora)» True a s ∧ test «shmuel-(amora)» False a s ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.RenunciationWithoutInstrument
