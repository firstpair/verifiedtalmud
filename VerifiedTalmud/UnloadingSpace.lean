import VerifiedTalmud.Catalog

namespace Talmud.UnloadingSpace
open Catalog

/- SOURCE: Bava Batra 11b:2-4.
MODELING: Label the coop, half-roofed house and ordinary open portico by the authorities answering the questions. On these cases test whether either lack of unloading need or availability of inside space suffices to deny a separate allowance. Distinguish the ordinary portico from the baraita’s special case. -/

def needs (p : Person) := p ≠ «rabbi-yannai»
def inside (p : Person) := p=«rav-huna» ∨ p=«rav-nachman-b-yaakov»
def outside (p : Person) := needs p ∧ ¬inside p

theorem difference : needs «rav-nachman-b-yaakov» ∧ ¬needs «rabbi-yannai» ∧ ¬outside «rav-nachman-b-yaakov» ∧ ¬outside «rabbi-yannai» := by
  unfold outside needs inside; decide

theorem minimal (n i : Prop) : (∀ p, (p=«rabbi-yannai» ∨ p=«rav-huna» ∨ p=«rav-nachman-b-yaakov») → ((n ∧ ¬needs p) ∨ (i ∧ inside p))) ↔ n ∧ i := by
  have x : «rabbi-yannai» ≠ «rav-huna» := by decide
  have y : «rabbi-yannai» ≠ «rav-nachman-b-yaakov» := by decide
  constructor
  · intro h; have a := h «rabbi-yannai» (by simp); have b := h «rav-nachman-b-yaakov» (by simp); unfold needs inside at *; grind
  · unfold needs inside; grind

end Talmud.UnloadingSpace
