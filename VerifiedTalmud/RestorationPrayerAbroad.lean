import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 57b:20. Rabbi Shimon ben Elazar extends the petition for a change of heart beyond the Land.
MODEL: Compare required petitions over qualifying sightings at home and abroad. Count requirements, not actual recitations.
-/
namespace Talmud.RestorationPrayerAbroad
open Catalog

def test (v : Person) (home abroad required : Nat) (extended : Prop) := v=«rabbi-shimon-b-elazar» ∧ (extended ∧ required=home+abroad ∨ ¬extended ∧ required=home)

theorem criterion (h a b c : Nat) (k : test «rabbi-shimon-b-elazar» h a b False) (q : test «rabbi-shimon-b-elazar» h a c True) :
    c-b=a ∧ (b=c ↔ a=0) := by
  simp [test] at * <;> grind

theorem boundary (h a b c : Nat) (k : test «rabbi-shimon-b-elazar» h a b False) (q : test «rabbi-shimon-b-elazar» h a c True) :
    b<c ∧ c≤2*b ↔ 0<a ∧ a≤h := by
  simp [test] at * <;> grind

end Talmud.RestorationPrayerAbroad
