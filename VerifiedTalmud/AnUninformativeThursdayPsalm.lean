import VerifiedTalmud.Catalog
/-! 31a:1. Use one identifier per psalm. Sing aloud fits both Thursday and Rosh HaShana, so even a practice of silence under unresolved conflict gives that psalm here. Always singing the weekday psalm and remaining silent when the candidate psalms differ make distinct predictions exactly when the two psalms differ. -/
namespace Talmud.AnUninformativeThursdayPsalm
open Catalog

def words : List String := ["שאני", "התם", "דשירה", "דיומיה", "היא"]

abbrev ordinary804 (daily _festival : Nat) : Option Nat := some daily
abbrev cautious804 (daily festival : Nat) : Option Nat := if daily = festival then some daily else none

theorem textualCase (p : Nat) :
    ((words.drop 0).take 5 = ["שאני", "התם", "דשירה", "דיומיה", "היא"]) ∧
    (ordinary804 p p = cautious804 p p) := by
  refine ⟨by decide, ?_⟩
  simp [ordinary804, cautious804]

theorem consequence (d f : Nat) :
    ((words.drop 0).take 5 = ["שאני", "התם", "דשירה", "דיומיה", "היא"]) ∧
    (ordinary804 d f ≠ cautious804 d f ↔ d ≠ f) := by
  refine ⟨by decide, ?_⟩
  by_cases h : d = f <;> simp [ordinary804, cautious804, h]

end Talmud.AnUninformativeThursdayPsalm
