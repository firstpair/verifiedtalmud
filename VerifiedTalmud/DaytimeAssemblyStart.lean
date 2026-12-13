import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 12b:13. Zeira invokes daytime assembly. Rav Shisha supports a morning start against the noon proposal.
MODEL: Model only possible starting times. Place noon strictly between morning and evening and test the morning reading against the broader daytime premise.
-/
namespace Talmud.DaytimeAssemblyStart
open Catalog

def test (v : Person) (morning noon evening start : Nat) := morning<noon ∧ noon<evening ∧ (v=«rav-zera» ∧ morning≤start ∧ start<evening ∨ v=«rav-shesha-b-rav-idi» ∧ start=morning)

theorem criterion (m n e s : Nat) :
    test «rav-zera» m n e s ∧ ¬test «rav-shesha-b-rav-idi» m n e s ↔ m<n ∧ n<e ∧ m<s ∧ s<e := by
  simp [test,«rav-zera»,«rav-shesha-b-rav-idi»] at * <;> grind

theorem boundary (m n e : Nat) (_h : m<n) (_k : n<e) :
    test «rav-zera» m n e n ∧ ¬test «rav-shesha-b-rav-idi» m n e n ∧ test «rav-shesha-b-rav-idi» m n e m := by
  simp [test,«rav-zera»,«rav-shesha-b-rav-idi»] at * <;> grind

end Talmud.DaytimeAssemblyStart
