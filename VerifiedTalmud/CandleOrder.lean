import VerifiedTalmud.Catalog

namespace Talmud.CandleOrder
open Catalog

/- SOURCE: Berakhot 51b:15.
MODELING: Assign ordinal slots one to four as stated. Compare the schools, without attributing these sequences to their founders. -/

def first (candle : Nat) (grace : Nat) (spices : Nat) (close : Nat) := candle=1 ∧ grace=2 ∧ spices=3 ∧ close=4

def second (candle : Nat) (grace : Nat) (spices : Nat) (close : Nat) := candle=1 ∧ spices=2 ∧ grace=3 ∧ close=4

theorem invariantSum (candle : Nat) (grace : Nat) (spices : Nat) (close : Nat) : first candle grace spices close ∨ second candle grace spices close → candle+close=grace+spices ∧ close-candle=3 := by
  unfold first second at *
  grind

theorem distinguishingPair (candle : Nat) (grace : Nat) (spices : Nat) (close : Nat) : first candle grace spices close ∨ second candle grace spices close → (first candle grace spices close ↔ grace+1=spices) := by
  unfold first second at *
  grind

end Talmud.CandleOrder
