import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 50a:4-5. The argument compares less than one third for Rabbi Tarfon to less than one sixth for the Rabbis.
MODEL: Use a common positive base and integral differences. Compare thresholds only before resolving the waiver period.
-/
namespace Talmud.TarfonInterval
open Catalog

def test (v : Person) (base difference : Nat) := v=«rabbi-tarfon» ∧ 3*difference<base

theorem different (n d : Nat) :
    test «rabbi-tarfon» n d ∧ ¬(6*d<n) ↔ 3*d+1≤n ∧ n≤6*d := by
  simp [test] at * <;> omega

theorem existence (d : Nat) :
    (∃ n, test «rabbi-tarfon» n d ∧ ¬(6*d<n)) ↔ d>0 := by
  constructor
  · rintro ⟨n,p,k⟩; unfold test at p; omega
  · intro h; exact ⟨6*d,by simp [test]; omega,by omega⟩

end Talmud.TarfonInterval
