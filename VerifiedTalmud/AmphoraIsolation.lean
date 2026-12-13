import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 21:2:1. A crowded amphora requires a lift before tilting, an isolated one only a tilt.
MODEL: Count one tilt per amphora and one additional lift per crowded amphora in independent cases.
-/
namespace Talmud.AmphoraIsolation
open Catalog

def actions (alone crowded cost : Nat) := cost=alone+2*crowded

theorem criterion (a c n : Nat) (h : actions a c n) :
    n-(a+c)=c ∧ n≤2*(a+c) := by
  simp [actions] at * <;> grind

theorem boundary (a c n k : Nat) (h : actions a c n) (k' : k≤c) :
    actions (a+k) (c-k) (n-k) := by
  simp [actions] at * <;> grind

end Talmud.AmphoraIsolation
