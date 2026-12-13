import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:3:3. Rabbi Ila explains Rabbi Elazar by treating established signatories like testimony already investigated.
MODEL: For the disputed document compare an explicit confirmation requirement to acceptance of its proposed equivalent.
-/
namespace Talmud.SignaturesCourtEquivalent
open Catalog

def test (v : Person) (c s : Prop) := (v=«rabbi-elazar-b-pedat» ∨ v=«rabbi-ila-jerusalem») ∧ (c ∨ s)

theorem criterion (c s : Prop) :
    test «rabbi-elazar-b-pedat» c s ∧ ¬test «rabbi-ila-jerusalem» c False ↔ ¬c ∧ s := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-ila-jerusalem»] at * <;> grind

theorem boundary (c s : Prop) :
    test «rabbi-elazar-b-pedat» c s ∧ ¬test «rabbi-ila-jerusalem» False s ↔ c ∧ ¬s := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-ila-jerusalem»] at * <;> grind

end Talmud.SignaturesCourtEquivalent
