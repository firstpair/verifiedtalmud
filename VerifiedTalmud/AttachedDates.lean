import VerifiedTalmud.Catalog

namespace Talmud.AttachedDates
open Catalog

/- SOURCE: Ketubot 50b:10–11.
MODELING: Only the objection from movable property. Treat creditor eligibility as necessary for the daughter under Abaye’s comparison, without assuming sufficiency. The mat phrase can indicate ripeness rather than detachment. -/

def objection (speaker : Person) (attached creditor daughter : Prop) :=
  speaker = «abaye» ∧ (daughter → creditor) ∧ (creditor → attached)

def clarification (speaker : Person) (ripe attached : Prop) :=
  speaker = «rav-yosef-b-chiyya» ∧ ripe ∧ attached

theorem necessary {a c d} (h : objection «abaye» a c d) : ¬ a → ¬ d := by
  exact fun n yes => n (h.2.2 (h.2.1 yes))

theorem consistent (a : Prop) :
    (∃ c, objection «abaye» a c True) ↔ a := by
  constructor
  · rintro ⟨_,_,i,j⟩
    exact j (i trivial)
  · intro e
    exact ⟨True,rfl,id,fun _ => e⟩

theorem possibleBoth {r a} (h : clarification «rav-yosef-b-chiyya» r a) :
    ∀ d : Prop, ∃ c, objection «abaye» a c d := by
  exact fun _ => ⟨True,rfl,fun _ => trivial,fun _ => h.2.2⟩

end Talmud.AttachedDates
