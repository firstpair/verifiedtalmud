import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 63b:11-14. Rav limits paternal credibility to prohibition and Rav Hisda distinguishes offerings from punitive consequences.
MODEL: Compare these two instances of restricted credibility using a proposed common strength threshold. Each nonpunitive consequence must lie within that threshold and its corresponding punitive consequence beyond it.
-/
namespace Talmud.FatherEvidenceStrength
open Catalog

def test (v : Person) (n t p : Nat) := (v=«rav» ∨ v=«rav-chisda») ∧ (n≤t ∧ t<p)

theorem criterion (a b c t p : Nat) :
    test «rav» a t p ∧ test «rav-chisda» b t c ↔ max a b ≤ t ∧ t<min p c := by
  simp [test] <;> omega

theorem boundary (a b c p : Nat) :
    (∃ t : Nat, test «rav» a t p ∧ test «rav-chisda» b t c) ↔ max a b<min p c := by
  simp [test] <;> constructor
  · rintro ⟨t,ht⟩
    omega
  · intro h
    exact ⟨max a b, by omega⟩

end Talmud.FatherEvidenceStrength
