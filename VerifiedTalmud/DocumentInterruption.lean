import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 74a:10. Huna versus Judah on loss before payment of the conditional sum.
MODEL: Distinct times or an ordered event index. The instrument first becomes unavailable at loss. Payment occurs as stipulated.
-/
namespace Talmud.DocumentInterruption
open Catalog

def stands (v : Person) (delivery paid loss : Nat) :=
  (if v = «rav-huna» then delivery else paid) < loss

theorem window (d p l : Nat) :
    (stands «rav-huna» d p l ∧ ¬ stands «rav-yehudah-b-yechezkel» d p l) ↔
    d<l ∧ l≤p := by
  simp [stands, «rav-huna», «rav-yehudah-b-yechezkel»]

theorem canDiffer (d p : Nat) :
    (∃ l, stands «rav-huna» d p l ∧ ¬ stands «rav-yehudah-b-yechezkel» d p l) ↔ d<p := by
  simp only [window]
  constructor
  · rintro ⟨l,a,b⟩; omega
  · intro h; exact ⟨p,h,Nat.le_refl p⟩

theorem direction (d p l : Nat) (h : d≤p)
    (a : stands «rav-yehudah-b-yechezkel» d p l) :
    stands «rav-huna» d p l := by
  simp [stands, «rav-huna», «rav-yehudah-b-yechezkel»] at *; omega

end Talmud.DocumentInterruption
