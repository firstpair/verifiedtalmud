import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 31a:5-7. Rav Pappa takes first to mean first among black bulls.
MODEL: Rank the candidate by preceding black and other bulls. The competing reading requires first overall.
-/
namespace Talmud.FirstBlackRank
open Catalog

def test (v : Person) (black other rank : Nat) := v=«rav-pappa» ∧ black=0 ∧ rank=black+other+1

theorem gap (b o r : Nat) (h : test «rav-pappa» b o r) :
    r≠1 ↔ 0<o := by
  simp [test] at * <;> omega

theorem recover (b r : Nat) :
    (∃ o, test «rav-pappa» b o r) ↔ b=0 ∧ 0<r := by
  constructor
  · rintro ⟨o,h⟩; simp [test] at h; omega
  · rintro ⟨x,h⟩; exact ⟨r-1,by simp [test,x]; omega⟩

end Talmud.FirstBlackRank
