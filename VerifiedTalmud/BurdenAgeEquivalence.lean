import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 60a:10. Rav Yosef endorses Rabbi Yehoshua after the age report and carrying description are equated.
MODEL: Represent the comparison by a shared endpoint within the reported four to five years, using whole year markers. This does not choose a universal age or address interruption.
-/
namespace Talmud.BurdenAgeEquivalence
open Catalog

def test (v w : Person) (a b t : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ w=«rav-yosef-b-chiyya» ∧ (4≤a ∧ a≤5 ∧ b=a ∧ t≤b)

theorem criterion (a b t : Nat) (h : test «rabbi-yehoshua-b-hananyah» «rav-yosef-b-chiyya» a b t) :
    t≤5 ∧ (4<t → a=5 ∧ b=5) := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (t : Nat) :
    test «rabbi-yehoshua-b-hananyah» «rav-yosef-b-chiyya» 5 5 t ∧ ¬test «rabbi-yehoshua-b-hananyah» «rav-yosef-b-chiyya» 4 4 t ↔ t=5 := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.BurdenAgeEquivalence
