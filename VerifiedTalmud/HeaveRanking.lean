import VerifiedTalmud.Catalog

namespace Talmud.HeaveRanking
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:5:1–2.
MODELING: Encode comparative praise as strict integer rank. Hanina son of Hillel raises the question about the phrase. The final reading is not assigned to him. Estimation lies outside the three explicit methods. -/

def among (speaker : Person) (count measure weigh : Nat) :=
  speaker = «hanina-son-of-rabbi-hillel» ∧ count < measure ∧ measure < weigh

def four (estimate count measure weigh : Nat) :=
  estimate < count ∧ count < measure ∧ measure < weigh

theorem hidden (e c m w : Nat)
    (h : among «hanina-son-of-rabbi-hillel» c m w) :
    four e c m w ↔ e < c := by
  exact ⟨fun x => x.1,fun x => ⟨x,h.2⟩⟩

theorem undecided (c m w : Nat) (pos : 0 < c)
    (h : among «hanina-son-of-rabbi-hillel» c m w) :
    (∃ e, four e c m w) ∧ (∃ e, ¬ four e c m w) := by
  exact ⟨⟨0,(hidden _ _ _ _ h).mpr pos⟩,
    ⟨w,fun k => by have := k.1; have := h.2; omega⟩⟩

theorem highestStillInsufficient :
    ∃ e c m w, among «hanina-son-of-rabbi-hillel» c m w ∧
      e < w ∧ ¬ four e c m w := by
  exact ⟨3,1,2,4,⟨rfl,by decide,by decide⟩,by decide,
    fun h => absurd h.1 (by decide)⟩

end Talmud.HeaveRanking
