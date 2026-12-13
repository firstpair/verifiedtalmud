import VerifiedTalmud.Catalog
/-! Megillah 13b:8–11. SOURCE: named guards have separate
watches. One proposes covering both. MODEL: the identity of the volunteer
is unspecified, distinct duties remain assigned to distinct people. -/
namespace Talmud.GuardsDuty
open Catalog

def pair : List String := ["בגתן", "ותרש"]

def readNames : List String → List Person
  | ["בגתן","ותרש"] => [«bigthan»,«teresh»]
  | _ => []
def guard (p : Person) := p ∈ readNames pair
def covers (volunteer guardOnDuty : Person) := guard volunteer ∧ guard guardOnDuty
def missing (v p : Person) := covers v p ∧ p ≠ v

theorem two : readNames pair=[«bigthan»,«teresh»] ∧ (readNames pair).Nodup := by decide

theorem options (v : Person) : guard v ↔ v=«bigthan» ∨ v=«teresh» := by
  simp [guard,two.1]

theorem uncovered (v p : Person) :
    missing v p ↔ (v=«bigthan» ∧ p=«teresh») ∨ (v=«teresh» ∧ p=«bigthan») := by
  have ne : «bigthan» ≠ «teresh» := by decide
  unfold missing covers
  rw [options,options]
  grind

theorem uniqueAbsence (v : Person) (h : guard v) :
    ∃ p, missing v p ∧ ∀ q, missing v q → q=p := by
  rcases (options v).mp h with rfl|rfl
  · exact ⟨«teresh»,(uncovered _ _).mpr (Or.inl ⟨rfl,rfl⟩),by
      intro q k; rcases (uncovered _ _).mp k with k|k
      · exact k.2
      · exact False.elim ((by decide : «bigthan» ≠ «teresh») k.1)⟩
  · exact ⟨«bigthan»,(uncovered _ _).mpr (Or.inr ⟨rfl,rfl⟩),by
      intro q k; rcases (uncovered _ _).mp k with k|k
      · exact False.elim ((by decide : «teresh» ≠ «bigthan») k.1)
      · exact k.2⟩

theorem undetermined : missing «bigthan» «teresh» ∧ missing «teresh» «bigthan» := by
  simp only [uncovered]
  decide

end Talmud.GuardsDuty
