import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 22a:3-6. Rava places the two declarations at the beginning and end of the final peruta of service.
MODEL: Use distinct endpoints of a positive duration ending at release. Test the timing requirement only.
-/
namespace Talmud.LastPeruta
open Catalog

def test (v : Person) (release duration first last : Nat) := v=«rava» ∧ 0<duration ∧ first+duration=release ∧ last=release

theorem unique (r d a b : Nat) (h : test «rava» r d a b) :
    a<b ∧ b-a=d := by
  simp [test] at * <;> omega

theorem existence (r d : Nat) :
    (∃ a, test «rava» r d a r) ↔ 0<d ∧ d≤r := by
  constructor
  · rintro ⟨a,h⟩; simp [test] at h; omega
  · intro h; exact ⟨r-d,by simp [test]; omega⟩

end Talmud.LastPeruta
