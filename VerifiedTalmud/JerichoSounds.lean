import VerifiedTalmud.Catalog
/-! Tamid 30b:5–6. SOURCE: two adjacent lists using the repeated
formula מיריחו היו שומעין. MODEL: count occurrences separately from
distinct sounds. The optional high priest's voice is marked separately.
No claim about physical audibility or frequency of performances. -/
namespace Talmud.JerichoSounds
open Catalog

def cymbals : List String := ["בן", "ארזה", "מקיש", "בצלצל"]
def herald : List String := ["גביני", "כרוז"]
def mechanism : List String := ["העץ", "שעשה", "בן", "קטין", "מוכני", "לכיור"]

inductive Sound | gate | shovel | song | cymbal | flute | call | pulley | horn | voice
  deriving DecidableEq

open Sound
def earlier : List Sound := [gate,shovel,song,cymbal,flute]
def later : List Sound := [call,pulley,song,horn]
def heard (extra : Bool) := earlier ++ later ++ (if extra then [voice] else [])

def associated (p : Person) (s : Sound) :=
  (p=«ben-arza» ∧ s=cymbal) ∨ (p=«gevini-the-crier» ∧ s=call) ∨ (p=«ben-qatin» ∧ s=pulley)

theorem common (s : Sound) : s ∈ earlier ∧ s ∈ later ↔ s=song := by
  cases s <;> decide

theorem names (p : Person) (s : Sound) (h : associated p s) (e : Bool) :
    (heard e).count s = 1 := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> cases e <;> decide

theorem attribution (s : Sound) (p q : Person)
    (a : associated p s) (b : associated q s) : p=q := by
  unfold associated at *
  grind

theorem locate (p : Person) (s : Sound) (h : associated p s) :
    (s ∈ earlier ↔ p=«ben-arza») ∧ (s ∈ later ↔ p=«gevini-the-crier» ∨ p=«ben-qatin») := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem twice (s : Sound) (b : Bool) :
    (heard b).count s = 2 ↔ s=song := by
  cases b <;> cases s <;> decide

theorem counts (e : Bool) (p : Person) (s : Sound) (h : associated p s) :
    (heard e).length = (heard e).eraseDups.length + (heard e).count s := by
  rw [names p s h]
  cases e <;> decide

theorem separate (b : Bool) :
    (heard b).count cymbal + (heard b).count call + (heard b).count pulley = 3 ∧
    associated «ben-arza» cymbal ∧ associated «gevini-the-crier» call ∧ associated «ben-qatin» pulley := by
  unfold associated
  cases b <;> decide

end Talmud.JerichoSounds
