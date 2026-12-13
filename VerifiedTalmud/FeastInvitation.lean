import VerifiedTalmud.Catalog
/-! Gittin 55b:16–18. Compare the requested guest with the one
brought by the servant. The final shared word is not a sufficient key. -/
namespace Talmud.FeastInvitation
open Catalog

def requested : List String := ["קמצא"]
def brought : List String := ["בר", "קמצא"]

def identifies (s : List String) (p : Person) :=
  (s = requested ∧ p = «kamtza») ∨ (s = brought ∧ p = «bar-kamtza»)
theorem collision : requested.getLast? = brought.getLast? ∧ requested ≠ brought := by decide
theorem decode (p : Person) : identifies requested p ↔ p = «kamtza» := by simp [identifies,collision.2]
theorem wrongGuest (p q : Person) (a : identifies requested p) (b : identifies brought q) :
    p = «kamtza» ∧ q = «bar-kamtza» ∧ p ≠ q := by
  have := collision.2
  have : «kamtza» ≠ «bar-kamtza» := by decide
  unfold identifies at *
  grind
theorem noKey : ¬∃ f : Option String → Person,
    f requested.getLast? = «kamtza» ∧ f brought.getLast? = «bar-kamtza» := by
  rintro ⟨f,h,k⟩
  rw [collision.1,k] at h
  exact (show «bar-kamtza» ≠ «kamtza» by decide) h

end Talmud.FeastInvitation
