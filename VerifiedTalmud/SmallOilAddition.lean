import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:1:20. Abbahu transmits Jonathan ben Akhmai’s rule of any added ordinary oil. Ḥiyya of Kefar Teḥumin is reported to have explained it.
MODEL: Hold the stated eve and household circumstances fixed. Test the addition threshold alone in positive units.
-/
namespace Talmud.SmallOilAddition
open Catalog

def test (v : Person) (initial final : Nat) := (v=«rebbi-hiyya-from-kefar-tehumin» ∨ v=«rabbi-yonatan-b-akhmai») ∧ initial<final

theorem criterion (a b k : Nat) (h : test «rebbi-hiyya-from-kefar-tehumin» a b) :
    test «rabbi-yonatan-b-akhmai» a (b-k) ↔ k<b-a := by
  simp [test,«rebbi-hiyya-from-kefar-tehumin»,«rabbi-yonatan-b-akhmai»] at * <;> grind

theorem boundary (a b : Nat) :
    (∃ c, test «rebbi-hiyya-from-kefar-tehumin» a c ∧ test «rabbi-yonatan-b-akhmai» c b) ↔ a+2≤b := by
  constructor
  · rintro ⟨c,h,k⟩
    simp [test,«rebbi-hiyya-from-kefar-tehumin»,«rabbi-yonatan-b-akhmai»] at * <;> omega
  · intro h
    exact ⟨a+1,by simp [test,«rebbi-hiyya-from-kefar-tehumin»,«rabbi-yonatan-b-akhmai»] <;> omega⟩

end Talmud.SmallOilAddition
