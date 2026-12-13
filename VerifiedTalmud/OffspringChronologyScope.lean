import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 30b:22-23. Rav Nahman restricts Rabbi Eliezer’s dissent on offspring to a particular order of events.
MODEL: Model this reported version only. Let x be conception, y the disqualifying event with no tie, e selecting the dissent, and p permission to offer the offspring.
-/
namespace Talmud.OffspringChronologyScope
open Catalog

def test (v w : Person) (e p : Prop) (x y : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (x≠y ∧ (¬e → p) ∧ (e → (p ↔ y<x)))

theorem criterion (x y : Nat) :
    test «rav-nachman-b-yaakov» «rabbi-eliezer-b-hyrcanus» True True x y ∧ test «rav-nachman-b-yaakov» «rabbi-eliezer-b-hyrcanus» False True x y ↔ y<x := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (e p : Prop) (x y : Nat) (h : test «rav-nachman-b-yaakov» «rabbi-eliezer-b-hyrcanus» e p x y) :
    test «rav-nachman-b-yaakov» «rabbi-eliezer-b-hyrcanus» e p y x ↔ ¬e := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.OffspringChronologyScope
