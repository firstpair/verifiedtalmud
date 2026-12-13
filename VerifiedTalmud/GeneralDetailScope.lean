import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 21b:8-10. Rabbi and Rabbi Yose use different rules of textual expansion.
MODEL: Within the passage’s alternatives compare a metal-class requirement with the broader rule excluding a chemical. Model the classes as disjoint.
-/
namespace Talmud.GeneralDetailScope
open Catalog

def test (v : Person) (m c : Prop) := ¬c ∧ (v=«rabbi-yose-b-chalafta» ∨ v=«rabi» ∧ m)

theorem criterion (m c : Prop) :
    test «rabbi-yose-b-chalafta» m c ∧ ¬test «rabi» m c ↔ ¬m ∧ ¬c := by
  simp [test,«rabi»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (m c : Prop) (h : test «rabi» m c) :
    test «rabbi-yose-b-chalafta» (¬m) c ∧ ¬test «rabi» (¬m) c ∧ ¬test «rabbi-yose-b-chalafta» m (¬c) := by
  simp [test,«rabi»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.GeneralDetailScope
