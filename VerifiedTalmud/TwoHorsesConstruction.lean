import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 8:4:4. Shmuel asks Rav Huna about a gift written as a sale and the two-horse image receives a divergent-directions explanation.
MODEL: For the later gloss model a single outcome that must agree with both constructions. Do not attribute a definitive invalidity ruling to Rav Huna or assume gifts always conflict with sales.
-/
namespace Talmud.TwoHorsesConstruction
open Catalog

def test (v w : Person) (g s o : Nat) := v=«shmuel-(amora)» ∧ w=«rav-huna» ∧ (o=g ∧ o=s)

theorem criterion (g s : Nat) :
    (∃ o : Nat, test «shmuel-(amora)» «rav-huna» g s o) ↔ g=s := by
  constructor
  · rintro ⟨o, ho⟩
    simp [test] at ho
    omega
  · intro h
    exact ⟨g, by simp [test,h]⟩

theorem boundary (g s o x y : Nat) (q : test «shmuel-(amora)» «rav-huna» g s o) :
    test «shmuel-(amora)» «rav-huna» (g+x) (s+y) (o+x) ↔ x=y := by
  simp [test,«shmuel-(amora)»,«rav-huna»] at * <;> grind

end Talmud.TwoHorsesConstruction
