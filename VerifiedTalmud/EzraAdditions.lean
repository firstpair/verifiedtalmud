import VerifiedTalmud.Catalog

namespace Talmud.EzraAdditions
open Catalog

/- SOURCE: Shevuot 16a:2–4.
MODELING: Finite, nonempty list of distinct procedures. Count only those performed. Existing sanctity and a fresh consecration are independent grounds in the reconstruction. -/

def sufficient (p : Person) (done total : Nat) :=
  (p = «rav-huna» ∧ done = total) ∨ (p = «rav-nachman-b-yaakov» ∧ done > 0)
def commemorates (actor : Person) (old : Prop) (d n : Nat) :=
  actor = «ezra» ∧ (old ∨ sufficient «rav-huna» d n)

theorem exactlyPartial (d n : Nat) (le : d ≤ n) :
    sufficient «rav-nachman-b-yaakov» d n ∧ ¬ sufficient «rav-huna» d n ↔
    0 < d ∧ d < n := by
  have e : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  simp [sufficient,e,Ne.symm e]
  omega

theorem distinguishable (n : Nat) :
    (∃ d, d ≤ n ∧ sufficient «rav-nachman-b-yaakov» d n ∧
      ¬ sufficient «rav-huna» d n) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨d,le,gap⟩
    have := (exactlyPartial d n le).mp gap
    omega
  · intro h
    exact ⟨1,by omega,(exactlyPartial 1 n (by omega)).mpr (by omega)⟩

theorem earlier {d n} (h : d < n) (old : Prop) :
    commemorates «ezra» old d n ↔ old := by
  have e : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  simp [commemorates,sufficient,e,Nat.ne_of_lt h]

end Talmud.EzraAdditions
