import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 25b:6. Rabbi Meir points to enjoyment. Rabbi Tarfon names a hundred vineyards, fields and workers each.
MODEL: Treat the quantities as minima and satisfaction as independent of holdings.
-/
namespace Talmud.WealthCriteria
open Catalog

def test (v : Person) (enjoys : Prop) (a b c : Nat) := if v=«rabbi-meir» then enjoys else 100≤a ∧ 100≤b ∧ 100≤c

theorem budget (a b c : Nat) (h : a+b+c≤300) (p : Prop) :
    test «rabbi-tarfon» p a b c ↔ a=100 ∧ b=100 ∧ c=100 := by
  simp [test,«rabbi-meir»,«rabbi-tarfon»] at * <;> omega

theorem independent (p : Prop) :
    ∃ a b c, test «rabbi-tarfon» p a b c ∧ (test «rabbi-meir» p a b c ↔ p) := by
  exact ⟨100,100,100,by simp [test,«rabbi-meir»,«rabbi-tarfon»]⟩

end Talmud.WealthCriteria
