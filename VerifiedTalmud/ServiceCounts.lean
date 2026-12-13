import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:5:9. Rabbi Ḥiyya counts two and Bar Kappara one in the overlapping service cases.
MODEL: Sum across independently counted examples only. No assumption of separate liability for acts in one lapse.
-/
namespace Talmud.ServiceCounts
open Catalog

def test (v : Person) (n c t : Nat) := (v=«rabbi-chiyya» ∧ t=c+2*n) ∨ (v=«bar-kappara» ∧ t=c+n)

theorem criterion (n c x y : Nat) (h : test «rabbi-chiyya» n c x) (k : test «bar-kappara» n c y) :
    x-y=n ∧ 2*y-x=c := by
  simp [test,«rabbi-chiyya»,«bar-kappara»] at * <;> grind

theorem boundary (x y : Nat) :
    (∃ n c, test «rabbi-chiyya» n c x ∧ test «bar-kappara» n c y) ↔ y≤x ∧ x≤2*y := by
  constructor
  · rintro ⟨n,c,h,k⟩
    simp [test,«rabbi-chiyya»,«bar-kappara»] at * <;> omega
  · intro h
    exact ⟨x-y,2*y-x,by simp [test,«rabbi-chiyya»,«bar-kappara»] <;> omega⟩

end Talmud.ServiceCounts
