import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 109b:1-3. Rabbi Ḥiyya measures Solomon’s sea in 150 baths. The Gemara proposes it as an alternative for immersing the table.
MODEL: Use three cubic cubits and forty se’a per bath. Test volume only, since width is a separate constraint.
-/
namespace Talmud.SeaCapacity
open Catalog

def test (v : Person) (used left : Nat) := v=«rabbi-chiyya» ∧ used+left=150*40

theorem exchange (s r : Nat) (h : test «rabbi-chiyya» s r) (c : Nat) :
    40*c ≤ 3*r ↔ 3*s+40*c ≤ 18000 := by
  simp [test] at * <;> omega

theorem fullBaths (s r : Nat) (h : test «rabbi-chiyya» s r) :
    s/40+r/40=150 ↔ s%40=0 := by
  simp [test] at * <;> omega

end Talmud.SeaCapacity
