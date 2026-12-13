import VerifiedTalmud.Catalog

namespace Talmud.FestivalInterval
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 2:3:3.
MODELING: The schools differ over a unique day versus a finite festival window. Abba Shaul’s stove analogy is modeled separately as a transfer from the closed to the open case. -/

def fixed (allowed : Nat → Prop) := ∃ last, ∀ d, allowed d → d ≤ last
def one (allowed : Nat → Prop) := ∀ i j, allowed i → allowed j → i = j

theorem festival (last : Nat) (many : 2 ≤ last) :
    fixed (fun d => 1 ≤ d ∧ d ≤ last) ∧ ¬ one (fun d => 1 ≤ d ∧ d ≤ last) := by
  exact ⟨⟨last,fun _ h => h.2⟩,fun h =>
    absurd (h 1 2 ⟨by decide,by omega⟩ ⟨by decide,many⟩) (by decide)⟩

def stove (speaker : Person) (allowed : Bool → Prop) :=
  speaker = «abba-shaul» ∧ allowed false ∧ (allowed false → allowed true)

theorem fullRange (r : Bool → Prop) :
    stove «abba-shaul» r ↔ ∀ b, r b := by
  constructor
  · rintro ⟨_,h,e⟩ b
    cases b
    · exact h
    · exact e h
  · exact fun h => ⟨rfl,h _,fun _ => h _⟩

theorem missingTransfer : ∃ r, r false ∧ ¬ stove «abba-shaul» r := by
  exact ⟨fun b => b = false,rfl,fun h => Bool.noConfusion ((fullRange _).mp h true)⟩

end Talmud.FestivalInterval
