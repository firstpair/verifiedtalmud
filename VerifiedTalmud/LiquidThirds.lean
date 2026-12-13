import VerifiedTalmud.Catalog

namespace Talmud.LiquidThirds
open Catalog

/- SOURCE: Bava Metzia 42a:6.
MODELING: For an unprotected twilight deposit model Rava’s report of Samuel’s exception in elapsed ticks after Sabbath. Extra time for a scholar’s possible havdala needs is a parameter, not a fixed textual duration. -/

def overdue (p : Person) (elapsed needed extra : Nat) := p=rava ∧ needed+extra ≤ elapsed

theorem gap (t n e : Nat) : overdue rava t n 0 ∧ ¬overdue rava t n e ↔ n≤t ∧ t-n<e := by
  unfold overdue at *
  grind

theorem shift (t n e : Nat) : overdue rava (t+e) n e ↔ overdue rava t n 0 := by
  unfold overdue at *
  grind

/- SOURCE: Bava Metzia 42a:8–9.
MODELING: Ashi distinguishes the three-handbreadth comparison for bread from the money case. Use the one-handbreadth figure from Rafram of Sikhera’s separate answer, with no identification among unqualified Rafram entries. Consider only the textual comparison of measures. -/

def comparison (p : Person) (bread money : Nat) :=
 p=«rav-ashi» ∧ bread=3 ∧ money<3

theorem notEqual (a b : Nat) (h : comparison «rav-ashi» a b) : a≠b := by
  unfold comparison at *
  grind

theorem possibilities (n : Nat) (h : 0<n) : comparison «rav-ashi» 3 n ↔ n=1 ∨ n=2 := by
  unfold comparison at *
  grind

end Talmud.LiquidThirds
