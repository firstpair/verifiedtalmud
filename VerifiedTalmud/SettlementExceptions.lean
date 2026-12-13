import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 62a:4. Ameimar invokes the absence of two exceptional birds in settled places against the identification concern.
MODEL: Model the justification only for a nonpredatory bird with one sign in the stated locality. Neither potential exception is assumed present.
-/
namespace Talmud.SettlementExceptions
open Catalog

def test (v : Person) (recognizes first second : Prop) := recognizes ∨ (v=«amemar» ∧ ¬first ∧ ¬second)

theorem difference (r a b : Prop) :
    test «amemar» r a b ∧ ¬test «rav-nachman-b-yaakov» r a b ↔ ¬r ∧ ¬a ∧ ¬b := by
  simp [test,«amemar»,«rav-nachman-b-yaakov»] at * <;> grind

theorem robust (r : Prop) :
    (∀ a b, test «amemar» r a b) ↔ r := by
  constructor
  · intro h; simpa [test] using h True True
  · intro h a b; exact Or.inl h

end Talmud.SettlementExceptions
