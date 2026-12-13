import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 111a:4-6. Rabbi Yose bar Ḥanina accounts for three oaths. Rabbi Levi counts those three and another three.
MODEL: Count distinct entries accounted for in the common and supplementary groups. Compare completeness of the two lists without resolving other readings of the verse.
-/
namespace Talmud.SixOathAccounting
open Catalog

def test (v : Person) (base extra : Nat) := base≤3 ∧ extra≤3 ∧ (v=«rabbi-yose-b-chanina» ∧ base=3 ∨ v=«rabbi-levi» ∧ base+extra=6)

theorem criterion (b e : Nat) :
    test «rabbi-levi» b e ↔ test «rabbi-yose-b-chanina» b e ∧ e=3 := by
  simp [test,«rabbi-yose-b-chanina»,«rabbi-levi»] at * <;> grind

theorem boundary (b e k : Nat) (h : test «rabbi-yose-b-chanina» b e) :
    test «rabbi-levi» b (e+k) ↔ k=3-e := by
  simp [test,«rabbi-yose-b-chanina»,«rabbi-levi»] at * <;> grind

end Talmud.SixOathAccounting
