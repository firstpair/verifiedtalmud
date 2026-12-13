import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 103a:4-6. Rabbi Hiyya bar Yosef explains Rabbi Yehuda’s exclusion through surplus offerings, challenged under individual allocation.
MODEL: Test only whether the community-versus-person rationale supports the exclusion, not whether another rationale could work.
-/
namespace Talmud.SurplusOfferingInterpretation
open Catalog

def test (v w : Person) (s c x : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rav-hiyya-b-yosef» ∧ (s ∧ (c → x) ∧ (x → c))

theorem criterion (s c : Prop) :
    test «rabbi-yehudah-b-ilai» «rav-hiyya-b-yosef» s c True ↔ s ∧ c := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-hiyya-b-yosef»] at * <;> grind

theorem boundary (s c x : Prop) (h : test «rabbi-yehudah-b-ilai» «rav-hiyya-b-yosef» s c x) :
    test «rabbi-yehudah-b-ilai» «rav-hiyya-b-yosef» s (¬c) (¬x) ∧ ¬test «rabbi-yehudah-b-ilai» «rav-hiyya-b-yosef» s (¬c) x := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-hiyya-b-yosef»] at * <;> grind

end Talmud.SurplusOfferingInterpretation
