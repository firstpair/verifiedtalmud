import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 19a:7-8. Rabbi Yehuda requires both neighbors to keep three handbreadths and plaster in crumbling rock.
MODEL: Assume the plastering condition already met. Measure perpendicular offsets on opposite sides of one line.
-/
namespace Talmud.LimeMargins
open Catalog

def test (v : Person) (left right : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 3≤left ∧ 3≤right

theorem movement (a b k : Nat) (h : test «rabbi-yehudah-b-ilai» a b) :
    test «rabbi-yehudah-b-ilai» (a+k) (b-k) ↔ k≤b-3 := by
  simp [test] at * <;> omega

theorem split (t : Nat) :
    (∃ a b, a+b=t ∧ test «rabbi-yehudah-b-ilai» a b) ↔ 6≤t := by
  constructor
  · rintro ⟨a,b,e,k⟩; unfold test at k; omega
  · intro h; exact ⟨3,t-3,by omega,by simp [test]; omega⟩

end Talmud.LimeMargins
