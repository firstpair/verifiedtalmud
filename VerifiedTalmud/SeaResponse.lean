import VerifiedTalmud.Catalog

namespace Talmud.SeaResponse
open Catalog

/- SOURCE: Sotah 30b:11–15.
MODELING: Phrases are represented by arbitrary natural-number labels. Track the words heard separately from the timing of the congregation’s response. Model the opening apart from later phrases. -/

def words (reader leader : Person) (song : Nat → Nat) (i x : Nat) :=
  leader = «moses» ∧ ((reader = Person.akiva ∧ x = song 0) ∨
    ((reader = «rabbi-eliezer-b-r-yose-hagelili» ∨ reader = «rabbi-nehemiyah») ∧ x = song i))

def together (reader : Person) (i : Nat) := reader = «rabbi-nehemiyah» ∧ 0 < i

theorem distinguish (s : Nat → Nat) (i : Nat) :
    (∃ x, words Person.akiva «moses» s i x ∧
        words «rabbi-eliezer-b-r-yose-hagelili» «moses» s i x) ↔ s i = s 0 := by
  have a : Person.akiva ≠ «rabbi-eliezer-b-r-yose-hagelili» := by decide
  have b : Person.akiva ≠ «rabbi-nehemiyah» := by decide
  simp [words,a,b,Ne.symm a,eq_comm]

theorem sameText (s : Nat → Nat) (i x : Nat) :
    words «rabbi-eliezer-b-r-yose-hagelili» «moses» s i x ↔
    words «rabbi-nehemiyah» «moses» s i x := by
  have a : «rabbi-eliezer-b-r-yose-hagelili» ≠ Person.akiva := by decide
  have b : «rabbi-nehemiyah» ≠ Person.akiva := by decide
  simp [words,a,b]

theorem timing (i : Nat) :
    together «rabbi-nehemiyah» i ∧ ¬ together «rabbi-eliezer-b-r-yose-hagelili» i ↔ 0 < i := by
  have a : «rabbi-eliezer-b-r-yose-hagelili» ≠ «rabbi-nehemiyah» := by decide
  simp [together,a]

theorem opening (s : Nat → Nat) :
    ∃ x, words Person.akiva «moses» s 0 x ∧ words «rabbi-nehemiyah» «moses» s 0 x := by
  exact ⟨s 0,⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,⟨rfl,Or.inr ⟨Or.inr rfl,rfl⟩⟩⟩

end Talmud.SeaResponse
