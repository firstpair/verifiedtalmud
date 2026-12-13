import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 47a:7. Rabbi Simai distinguishes liability for rounded and straight horns.
MODEL: Count individual acts classified under the cited distinction, not the number of offerings due. Let r count rounded and s straight instances and l and e those liable and exempt. Exemption alone does not imply permission.
-/
namespace Talmud.SimaiHornOutcome
open Catalog

def test (v : Person) (r s l e : Nat) := v=«rebbi-simai» ∧ (l=r ∧ l+e=r+s)

theorem criterion (r s l e : Nat) (q : test «rebbi-simai» r s l e) :
    e=s ∧ (l=e ↔ r=s) := by
  simp [test] at * <;> omega

theorem boundary (r s l e k : Nat) (h : test «rebbi-simai» r s l e) (q : k≤s) :
    test «rebbi-simai» (r+k) (s-k) (l+k) (e-k) ∧ (l+k)+(e-k)=r+s := by
  simp [test] at * <;> omega

end Talmud.SimaiHornOutcome
