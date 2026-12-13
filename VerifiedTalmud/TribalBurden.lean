import VerifiedTalmud.Catalog

namespace Talmud.TribalBurden
open Catalog
set_option autoImplicit false

def positions (p : Person) (c t : Prop) := p=«rabbi-meir» ∧ c ∧ ¬t ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬c ∧ t ∨ p=«shimon-bar-yochai» ∧ c ∧ t

theorem unionCases (c t : Prop) : (positions «rabbi-meir» c t ∨ positions «rabbi-yehudah-b-ilai» c t ∨ positions «shimon-bar-yochai» c t) ↔ c ∨ t := by
  unfold positions at *
  grind

theorem combined (c t : Prop) : (positions «rabbi-meir» c t ∨ positions «rabbi-yehudah-b-ilai» c t) ↔ (c ∨ t) ∧ ¬positions «shimon-bar-yochai» c t := by
  unfold positions at *
  by_cases hc : c <;> by_cases ht : t <;> simp [hc,ht] <;> decide

end Talmud.TribalBurden
