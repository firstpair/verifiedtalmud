import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 72a:7. Samuel and Yoḥanan’s reports yield opposite classifications if Mushekhei and Mushekanei are treated as one locality. The conclusion separates them.
MODEL: Assign one status per town, tracking the two reports as conditions on an otherwise arbitrary classification.
-/
namespace Talmud.SimilarTownNames
open Catalog

def test (v : Person) (town : Nat) (valid : Nat → Prop) := v=«shmuel-(amora)» ∧ valid town ∨ v=«rabbi-yochanan-b-napacha» ∧ ¬valid town

theorem criterion (a b : Nat) (f : Nat → Prop) (_h : test «shmuel-(amora)» a f) (_k : test «rabbi-yochanan-b-napacha» b f) :
    a≠b := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b : Nat) (_h : a≠b) :
    ∃ f, test «shmuel-(amora)» a f ∧ test «rabbi-yochanan-b-napacha» b f := by
  exact ⟨fun i => a=i,by simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»,_h]⟩

end Talmud.SimilarTownNames
