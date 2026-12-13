import VerifiedTalmud.Catalog
/-! 141a:9. DIVISION Rav Ashi’s report of reversed stipulations. The pair records the son’s and daughter’s portions in dinars. -/
namespace Talmud.TwinGiftShares
open Catalog

def gifts (p : Person) (boyFirst : Bool) : Nat × Nat :=
  if p = «rav-ashi» then if boyFirst then (200,0) else (100,100) else (0,0)

theorem guaranteed (n : Nat) : (∀ first, n ≤ (gifts «rav-ashi» first).1) ↔ n ≤ 100 := by
  constructor
  · intro h; exact h false
  · intro h first; cases first <;> simp [gifts] <;> omega

theorem uncertainty (x y : Nat)
    (total : x + y = (gifts «rav-ashi» true).1 + (gifts «rav-ashi» true).2)
    (equalSplit : x = (gifts «rav-ashi» false).1 + y) : x = 150 ∧ y = 50 := by
  simp [gifts] at *; omega

end Talmud.TwinGiftShares
