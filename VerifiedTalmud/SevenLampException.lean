import VerifiedTalmud.Catalog
/-! 24b:1–2. DISPUTE Compare the four stated numbers of branches and the two classes of material. -/
namespace Talmud.SevenLampException
open Catalog

def forbidden (p : Person) (wood : Bool) (arms : Nat) :=
  arms = 7 ∧ (p = «rabbi-yose-b-yehudah» ∨ wood = false)

theorem divergence (p : Person) (e : p ≠ «rabbi-yose-b-yehudah») (w : Bool) (n : Nat) :
    (forbidden «rabbi-yose-b-yehudah» w n ∧ ¬forbidden p w n) ↔ n = 7 ∧ w = true := by
  cases w <;> simp [forbidden,e]

theorem otherCounts (n : Nat) (h : 5 ≤ n ∧ n ≤ 8) :
    (∀ w, ¬forbidden «rabbi-yose-b-yehudah» w n) ↔ n = 5 ∨ n = 6 ∨ n = 8 := by
  simp [forbidden]; omega

end Talmud.SevenLampException
