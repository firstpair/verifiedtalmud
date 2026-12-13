import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 5:8:3. The reading of Rabbi Hiyya’s document requires refusal to predate subsequent inability.
MODEL: Encode the paragraph’s proposed temporal explanation only, with refusal, onset of inability, and documentation in that order.
-/
namespace Talmud.RebellionBeforeInability
open Catalog

def test (v : Person) (r i t : Nat) := v=«rabbi-chiyya» ∧ (r<i ∧ i≤t)

theorem criterion (r i t : Nat) (q : test «rabbi-chiyya» r i t) :
    r<t ∧ t-r=(i-r)+(t-i) := by
  simp [test] at * <;> grind

theorem boundary (r i t : Nat) (q : test «rabbi-chiyya» r i t) :
    ¬test «rabbi-chiyya» (r+1) i t ↔ i=r+1 := by
  simp [test] at * <;> grind

end Talmud.RebellionBeforeInability
