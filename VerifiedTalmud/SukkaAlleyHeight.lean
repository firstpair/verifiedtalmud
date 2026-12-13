import VerifiedTalmud.Catalog
/-! 2a:1–3. PARALLEL Focus on the height objection alone. Compare the sukkah and the requirement to lower an alley beam. -/
namespace Talmud.SukkaAlleyHeight
open Catalog

def tooHigh (p : Option Person) (height : Nat) := p ≠ some «rabbi-yehudah-b-ilai» ∧ 20 < height
def lower (p : Option Person) (height : Nat) := if p = some «rabbi-yehudah-b-ilai» then 0 else height - 20

theorem parallel (h : Nat) :
    (tooHigh none h ↔ 0 < lower none h) ∧
    (¬tooHigh (some «rabbi-yehudah-b-ilai») h ∧ lower (some «rabbi-yehudah-b-ilai») h = 0) := by
  simp [tooHigh,lower]; omega

theorem crossing (h : Nat) :
    (lower none h = lower (some «rabbi-yehudah-b-ilai») h ∧ lower none (h+1) ≠ lower (some «rabbi-yehudah-b-ilai») (h+1)) ↔
    h = 20 := by simp [lower]; omega

end Talmud.SukkaAlleyHeight
