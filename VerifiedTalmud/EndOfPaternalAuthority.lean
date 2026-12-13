import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 87a:6-7. Rava invokes the school of Rabbi Yishmael on transfer to the husband’s agents ending paternal annulment.
MODEL: Once transferred, a subsequent return does not reopen this power. Test only the exclusion on account of transfer.
-/
namespace Talmud.EndOfPaternalAuthority
open Catalog

def test (v : Person) (transfer returnDay now : Nat) := v=«rava» ∧ transfer≤returnDay ∧ transfer≤now

theorem criterion (t r n : Nat) (h : test «rava» t r n) :
    test «rava» t r (max n r) ∧ test «rava» t r (n+r) := by
  simp [test] at * <;> grind

theorem boundary (t r n k : Nat) (h : test «rava» t r n) :
    test «rava» (t+k) r n ↔ k≤min (r-t) (n-t) := by
  simp [test] at * <;> grind

end Talmud.EndOfPaternalAuthority
