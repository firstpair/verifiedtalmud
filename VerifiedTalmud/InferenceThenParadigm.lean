import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 50b:12-13. Rabbi Meir’s argument moves from animal to bird before proposing a further comparison. Rabbi Yirmeya asks about the second step.
MODEL: Model the second bridge conditionally because the argument continues beyond the folio. Do not assume general permission to chain derivations.
-/
namespace Talmud.InferenceThenParadigm
open Catalog

def test (v : Person) (animal bird final bridge : Prop) := v=«rabbi-meir» ∧ (animal → bird) ∧ (bird ∧ bridge → final)

theorem criterion (a b f c : Prop) (h : test «rabbi-meir» a b f c) (x : a) (n : ¬f) :
    b ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (a f c : Prop) :
    (∃ b : Prop, test «rabbi-meir» a b f c) ↔ (a ∧ c → f) := by
  constructor
  · rintro ⟨b,_,x,y⟩ k
    exact y ⟨x k.1,k.2⟩
  · intro h
    exact ⟨a,rfl,id,h⟩

end Talmud.InferenceThenParadigm
