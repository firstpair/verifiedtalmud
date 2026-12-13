import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 111a:6. Rabbi Simai applies the entry ratio to the exodus. Rava extends the analogy.
MODEL: Test the exact ratio on integral populations as a conditional reading, without a historical or predictive assertion.
-/
namespace Talmud.SimaiRatio
open Catalog

def test (v : Person) (total selected : Nat) := (v=«rebbi-simai» ∨ v=«rava») ∧ 600000*selected=2*total

theorem divisibility (t : Nat) :
    (∃ n, test «rebbi-simai» t n) ↔ t%300000=0 := by
  constructor
  · rintro ⟨n,h⟩; unfold test at h; omega
  · intro h; exact ⟨t/300000,Or.inl rfl,by omega⟩

theorem comparison (a b x y : Nat) (h : test «rebbi-simai» a x) (k : test «rava» b y) :
    (a≤b ↔ x≤y) ∧ b-a=300000*(y-x) := by
  simp [test,«rebbi-simai»,«rava»] at * <;> omega

end Talmud.SimaiRatio
