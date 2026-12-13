import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 37b:4. Abba bar Marta brings payment, withdraws after the remission statement, then returns saying “nevertheless.” Compare 37b:1–3.
MODEL: A voluntary gift after remission transfers cash without reviving a debt. Compare only the two responses after the creditor's declaration.
-/
namespace Talmud.RemittedDebt
open Catalog

def retained (payer recipient : Person) (insists : Prop) [Decidable insists] (amount : Nat) :=
  if payer = «abba-b-marta» ∧ recipient = «rabbah-b-nachmani» ∧ insists then amount else 0

theorem contrast (n : Nat) :
    retained «abba-b-marta» «rabbah-b-nachmani» True n >
    retained «abba-b-marta» «rabbah-b-nachmani» False n ↔ 0 < n := by
  simp [retained]

theorem onceOnly (n : Nat) :
    retained «abba-b-marta» «rabbah-b-nachmani» False n +
    retained «abba-b-marta» «rabbah-b-nachmani» True n = n := by
  simp [retained]

theorem recover (n : Nat) (h : 0 < n) (p : Prop) [Decidable p] :
    retained «abba-b-marta» «rabbah-b-nachmani» p n = n ↔ p := by
  by_cases k : p <;> simp [retained,k] <;> omega

end Talmud.RemittedDebt
