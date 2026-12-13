import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 61b:14-16. Rav and Samuel differ about waiting on an unspecified vow even where a trustee could provide support.
MODEL: Use the thirty-day support window and elapsed whole days with day zero as the outset. Assume no release of the vow. Explicit means the ordinary stated waiting case and the comparison is confined to this support setting.
-/
namespace Talmud.TrusteeDelayDispute
open Catalog

def test (v : Person) (e : Prop) (d : Nat) := d<30 ∧ (v=«rav» ∧ e ∨ v=«shmuel-(amora)»)

theorem criterion (e : Prop) (d : Nat) :
    test «shmuel-(amora)» e d ∧ ¬test «rav» e d ↔ ¬e ∧ d<30 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (e : Prop) (d k : Nat) (h : test «rav» e d) :
    ¬test «shmuel-(amora)» e (d+k) ↔ 0<30-d ∧ 30-d≤k := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.TrusteeDelayDispute
