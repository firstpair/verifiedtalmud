import VerifiedTalmud.Catalog
/-! 8b:11–12. The period of care before early transfer ceases to be the obstacle. Count elapsed days. -/
namespace Talmud.FirstbornWaitingDays
open Catalog

def words : List String := ["בדקה", "שלשים", "ובגסה", "חמשים", "יום"]

def period (p : Person) (herd : Bool) :=
  if p = «mar-zutra» then (if herd then 50 else 30) else 0
def early (p : Person) (herd : Bool) (n : Nat) := n < period p herd
theorem wording : words[1]? = some "שלשים" ∧ words[3]? = some "חמשים" ∧
    period «mar-zutra» true = period «mar-zutra» false + 20 := by decide
theorem split (d : Nat) : (early «mar-zutra» true d ∧ ¬ early «mar-zutra» false d) ↔ 30 ≤ d ∧ d < 50 := by
  simp [early,period,and_comm]
theorem remaining (d : Nat) (h : early «mar-zutra» false d) :
    period «mar-zutra» true - d = period «mar-zutra» false - d + 20 := by
  simp [early,period] at *; omega

end Talmud.FirstbornWaitingDays
