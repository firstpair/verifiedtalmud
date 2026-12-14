import VerifiedTalmud.Catalog

namespace Talmud.EarlyCrop
open Catalog

/- SOURCE: Rosh Hashanah 16a:4.
MODELING: Isolate Abaye’s timing inference. Assume a fixed growth duration and read success of the scheduling proposal as emergence strictly before judgment. This models chronology only. -/

def timely (p : Person) (sow : Nat) (duration : Nat) (judgment : Nat) := p=abaye ∧ sow+duration<judgment

theorem delayMargin (sow : Nat) (duration : Nat) (judgment : Nat) : timely abaye sow duration judgment → ∀ n : Nat, timely abaye (sow+n) duration judgment ↔ n<judgment-(sow+duration) := by
  unfold timely at *
  grind

theorem whenAccelerationHelps (sow : Nat) (duration : Nat) (judgment : Nat) : ¬timely abaye sow duration judgment → ((∃ s : Nat, s<sow ∧ timely abaye s duration judgment) ↔ duration<judgment) := by
  intro h
  unfold timely at *
  constructor
  · rintro ⟨s,_,_,h⟩; omega
  · intro k; exact ⟨0,by grind,rfl,by omega⟩

end Talmud.EarlyCrop
