import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 5:2:4. Yose ben Ḥanina limits disagreement to five places. Yoḥanan includes even one.
MODEL: Consider only the two reported distributions. Count distinct destinations with at least one fall each.
-/
namespace Talmud.TerumahDestinationScope
open Catalog

def test (v : Person) (places : Nat) := v=«rabbi-yose-b-chanina» ∧ places=5 ∨ v=«rabbi-yochanan-b-napacha» ∧ (places=1 ∨ places=5)

theorem criterion (p : Nat) :
    test «rabbi-yochanan-b-napacha» p ∧ ¬test «rabbi-yose-b-chanina» p ↔ p=1 := by
  simp [test,«rabbi-yose-b-chanina»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p : Nat) (_h : test «rabbi-yochanan-b-napacha» p) (_k : p>1) :
    ∀ loads : Nat → Nat, (∀ i, i<p → 0<loads i) → (loads 0 + loads 1 + loads 2 + loads 3 + loads 4 ≤ 5) → loads 0 = 1 := by
  intro f h s
  have h1 := h 1 (by simp [test,«rabbi-yose-b-chanina»,«rabbi-yochanan-b-napacha»] at * <;> grind)
  have h2 := h 2 (by simp [test,«rabbi-yose-b-chanina»,«rabbi-yochanan-b-napacha»] at * <;> grind)
  have h3 := h 3 (by simp [test,«rabbi-yose-b-chanina»,«rabbi-yochanan-b-napacha»] at * <;> grind)
  have h4 := h 4 (by simp [test,«rabbi-yose-b-chanina»,«rabbi-yochanan-b-napacha»] at * <;> grind)
  have h0 := h 0 (by omega)
  omega

end Talmud.TerumahDestinationScope
