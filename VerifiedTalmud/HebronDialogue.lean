import VerifiedTalmud.Catalog
/-! Tamid 30a:8 and Yoma 28b:11–13. DISPUTE: who answers yes?
MODEL: a transcript fixes words and leaves turn ownership open.
Separate a positive sighting from confirmation of the question. -/
namespace Talmud.HebronDialogue
open Catalog

inductive Site | roof | ground deriving DecidableEq
inductive Meaning | observation | wording deriving DecidableEq

def other : Site → Site | .roof => .ground | .ground => .roof

def exchange (teacher : Person) (start middle last : Site) (yes : Meaning) :=
  teacher=«mathatias-b-samuel» ∧ middle=other start ∧ last=other middle ∧
  yes=(if start=.roof then .observation else .wording)

theorem endpoints (i j k : Site) (m : Meaning) (h : exchange «mathatias-b-samuel» i j k m) : i=k ∧ j≠k := by
  obtain ⟨_,rfl,rfl,rfl⟩ := h
  cases i <;> decide

theorem reading (i j k : Site) (m : Meaning) (h : exchange «mathatias-b-samuel» i j k m) :
    m=.observation ↔ k=.roof := by
  obtain ⟨_,rfl,rfl,rfl⟩ := h
  cases i <;> decide

theorem complete (i : Site) : ∃ j k m, exchange «mathatias-b-samuel» i j k m := by
  exact ⟨other i, other (other i),_,rfl,rfl,rfl,rfl⟩

theorem ambiguous :
    (∃ i j k, exchange «mathatias-b-samuel» i j k .observation) ∧
      (∃ i j k, exchange «mathatias-b-samuel» i j k .wording) := by
  exact ⟨⟨.roof,.ground,.roof,rfl,rfl,rfl,rfl⟩,⟨.ground,.roof,.ground,rfl,rfl,rfl,rfl⟩⟩

theorem fixed (i j k j' k' : Site) (m m' : Meaning)
    (h : exchange «mathatias-b-samuel» i j k m) (h' : exchange «mathatias-b-samuel» i j' k' m') :
    j=j' ∧ k=k' ∧ m=m' := by
  unfold exchange at *
  grind

theorem questioner (i j k : Site) (m : Meaning) (h : exchange «mathatias-b-samuel» i j k m) :
    m=.wording ↔ j=.roof := by
  obtain ⟨_,rfl,rfl,rfl⟩ := h
  cases i <;> decide

end Talmud.HebronDialogue
