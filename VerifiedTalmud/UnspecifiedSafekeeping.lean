import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 47b:4-7. Rava reads permission as an undertaking by the owner, while Rabbi Yehuda HaNasi requires express acceptance.
MODEL: Model a permitted entry. Test only responsibility on an undertaking of custody. Flags mark express owner and potter commitments, followed by the two resulting responsibilities. Rava’s reconciliation assigns the unstated undertaking only to the owner.
-/
namespace Talmud.UnspecifiedSafekeeping
open Catalog

def test (v : Person) (a b c d : Prop) := (v=«rabi» ∧ (a ↔ c) ∨ v=«rava» ∧ c) ∧ (b ↔ d)

theorem criterion (a b c d : Prop) :
    test «rava» a b c d ∧ ¬test «rabi» a b c d ↔ ¬a ∧ c ∧ (b ↔ d) := by
  simp [test,«rabi»,«rava»] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rava» a b c d) :
    test «rabi» a b d c ↔ a ∧ b := by
  simp [test,«rabi»,«rava»] at * <;> grind

end Talmud.UnspecifiedSafekeeping
