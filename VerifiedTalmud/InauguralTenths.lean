import VerifiedTalmud.Catalog

namespace Talmud.InauguralTenths
open Catalog

/- SOURCE: Menachot 78a:10–11.
MODELING: Count tenths of an ephah due at inauguration. Prior counts the ordinary inauguration tenth already discharged, zero or one. Keep the daily tenth and high-priest inauguration distinct. -/

def hisda (p : Person) (total : Nat) (prior : Nat) := p=«rav-chisda» ∧ prior=1 ∧ total=2

def mar (p : Person) (total : Nat) (prior : Nat) := p=«mar-b-rav-ashi» ∧ prior=0 ∧ total=3

theorem lifetimeInaugurationBudget (total : Nat) (prior : Nat) : hisda «rav-chisda» total prior ∨ mar «mar-b-rav-ashi» total prior ↔ prior≤1 ∧ prior+total=3 := by
  unfold hisda mar at *
  grind

theorem combinedRequisition (a : Nat) (b c d : Nat) : (hisda «rav-chisda» a b ∨ mar «mar-b-rav-ashi» a b) → (hisda «rav-chisda» c d ∨ mar «mar-b-rav-ashi» c d) → (a+c=5 ↔ b+d=1) := by
  unfold hisda mar at *
  grind

end Talmud.InauguralTenths
