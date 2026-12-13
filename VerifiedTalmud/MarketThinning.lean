import VerifiedTalmud.Catalog
/-! 3:2:4. Apply Zeira’s qualification to Judah’s contrast. Compare assessment bases in units of produce without imposing a fixed rate of peah. -/
namespace Talmud.MarketThinning
open Catalog

def base (who : Person) (market planned : Bool) (left removed : Nat) :=
  if market && (decide (who = «rabbi-yehudah-b-ilai») || planned) then left else left+removed

theorem gap (m p : Bool) (a b : Nat) :
    base «rabbi-yehudah-b-ilai» m p a b < base «rav-zera» m p a b ↔ m = true ∧ p = false ∧ 0 < b := by
  cases m <;> cases p <;> simp [base,show «rav-zera» ≠ «rabbi-yehudah-b-ilai» by decide]

theorem full (m p : Bool) (a b : Nat) (pos : 0 < b) :
    base «rav-zera» m p a b = a+b ↔ m = false ∨ p = false := by
  cases m <;> cases p <;> simp [base,show «rav-zera» ≠ «rabbi-yehudah-b-ilai» by decide] <;> omega

theorem cannotTell (p : Bool) (a b : Nat) :
    base «rabbi-yehudah-b-ilai» false p a b = base «rav-zera» false (!p) a b := by
  simp [base]

end Talmud.MarketThinning
