import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:1:18. Rabbi Shmuel bar Nahmani contrasts David’s full measure of days with the prospect of Solomon’s Temple.
MODEL: Model a proposed acceleration of the succession by cutting the remaining allotment. Require delivery of every promised day and place the successor’s building no earlier than the end. No actual chronology is assumed.
-/
namespace Talmud.DavidFullDaysPromise
open Catalog

def test (v w : Person) (e r t : Nat) := v=«king-david» ∧ w=«king-solomon» ∧ (e+r≤t)

theorem criterion (e r t k : Nat) (q : k≤t) :
    test «king-david» «king-solomon» e r (t-k) ↔ test «king-david» «king-solomon» e r t ∧ k≤t-(e+r) := by
  simp [test,«king-david»,«king-solomon»] at * <;> grind

theorem boundary (e r t k : Nat) (h : test «king-david» «king-solomon» e (r+k) t) :
    test «king-david» «king-solomon» (e+k) r t ∧ k≤t-e ∧ t-(e+r+k)=t-(e+k+r) := by
  simp [test,«king-david»,«king-solomon»] at * <;> grind

end Talmud.DavidFullDaysPromise
