import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 101b:3. Rav Safra cites boats that separate and are tied again, restoring previous permission.
MODEL: Fix a valid prior eruv and one break followed by restoration. Times index states after events.
-/
namespace Talmud.ReboundBoats
open Catalog

def test (v : Person) (cut tied now : Nat) := v=«rav-safra» ∧ (now<cut ∨ tied≤now)

theorem interruption (c t : Nat) :
    (∃ n, ¬test «rav-safra» c t n) ↔ c<t := by
  constructor
  · rintro ⟨n,h⟩; simp [test] at h; omega
  · intro k; exact ⟨c,by simp [test]; omega⟩

theorem resume (c t n k : Nat) (h : ¬test «rav-safra» c t n) :
    test «rav-safra» c t (n+k) ↔ t-n≤k := by
  simp [test] at * <;> omega

end Talmud.ReboundBoats
