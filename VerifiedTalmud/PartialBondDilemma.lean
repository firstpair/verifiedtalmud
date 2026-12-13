import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 5:1:7. Rabban Gamliel concedes the efficacy of a third act after an initial act and intercourse. The discussion excludes both complete effect and no effect of the first act.
MODEL: Use the common logic of the two sequences. Full first effect bars the third act and a null first effect allows the intervening act to exhaust the bond.
-/
namespace Talmud.PartialBondDilemma
open Catalog

def test (v : Person) (positive complete middleExhausts third : Prop) := v=«rabban-gamliel» ∧ (complete → ¬third) ∧ (¬positive → middleExhausts) ∧ (middleExhausts → ¬third)

theorem criterion (p c m t : Prop) (h : test «rabban-gamliel» p c m t) (k : t) :
    p ∧ ¬c ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (p c : Prop) :
    (∃ m : Prop, test «rabban-gamliel» p c m True) ↔ p ∧ ¬c := by
  constructor
  · rintro ⟨m,h⟩
    simp [test] at * <;> grind
  · intro h
    exact ⟨False,by simp [test] <;> grind⟩

end Talmud.PartialBondDilemma
