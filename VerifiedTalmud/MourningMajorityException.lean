import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 20a:13. Rabbi Yohanan follows Rabbi Akiva in the mourning case despite the ordinary rule favoring a stringent majority.
MODEL: Hold the single lenient versus many stringent configuration fixed. The flags mark the specific exception, adoption of the lenient view and adoption of the majority view. Test whether both decision principles can be used without a priority rule.
-/
namespace Talmud.MourningMajorityException
open Catalog

def test (v w : Person) (e l m : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-akiva» ∧ ((e → l) ∧ (¬e → m) ∧ ¬(l ∧ m))

theorem criterion (e l m : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-akiva» e l m) :
    (l ↔ e) ∧ (m ↔ ¬e) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-akiva»] at * <;> grind

theorem boundary (l m : Prop) :
    ¬(test «rabbi-yochanan-b-napacha» «rabbi-akiva» True l m ∧ test «rabbi-yochanan-b-napacha» «rabbi-akiva» False l m) ∧ (test «rabbi-yochanan-b-napacha» «rabbi-akiva» True l m ↔ test «rabbi-yochanan-b-napacha» «rabbi-akiva» False m l) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-akiva»] at * <;> grind

end Talmud.MourningMajorityException
