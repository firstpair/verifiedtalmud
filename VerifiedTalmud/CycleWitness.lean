import VerifiedTalmud.FestivalDays
import VerifiedTalmud.Catalog

namespace Talmud.CycleWitness
open Catalog FestivalDays

/- SOURCE: Avodah Zarah 6a:8–9.
MODELING: Apply the imported weekly model to Tahlifa’s report in Shmuel’s name for Ishmael. Compare the inclusive alternatives by counting what is lost at either margin. Do not extend the result to the Sages. -/

def transmitted (p : Person) (b a : Nat) :=
  p = «rav-tahlifa-bar-avdimi» ∧ report «shmuel-(amora)» «rabbi-yishmael-b-elisha» b a

theorem shortening (b a x y : Nat) (h : transmitted «rav-tahlifa-bar-avdimi» b a) :
    entire (b-x) (a-y) 7 ↔ x = 0 ∧ y = 0 := by
  have k := h.2
  rw [cycle_criterion,k.2.2.1,k.2.2.2]
  omega

theorem recover (b a : Nat) (h : transmitted «rav-tahlifa-bar-avdimi» b a)
    (period : Nat) :
    entire b a period ∧ ¬entire (b-1) a period ↔ period = 7 := by
  have k := h.2
  rw [cycle_criterion,cycle_criterion,k.2.2.1,k.2.2.2]
  omega

theorem twoSided (b a d : Nat) (h : transmitted «rav-tahlifa-bar-avdimi» b a) :
    (d < 7 ∧ covered b a 7 d ∧ ¬covered (b-1) (a-1) 7 d)
      ↔ d = 3 ∨ d = 4 := by
  obtain ⟨_,_,rfl,rfl⟩ := h.2
  unfold covered
  omega

end Talmud.CycleWitness
