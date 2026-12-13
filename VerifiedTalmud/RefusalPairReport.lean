import VerifiedTalmud.Catalog
/-! 107b:11. TRANSMISSION Follow the names as printed on this folio, which differ from the parallel at 101b:9. -/
namespace Talmud.RefusalPairReport
open Catalog

def pair : List Person := [«rabbi-yose-b-yehudah»,«rabbi-elazar-b-shimon»]
def acceptsTwo (p : Person) := p ∈ pair ∨ p = «rav-nachman-b-yaakov»

theorem roster (p : Person) :
    (acceptsTwo p ∧ p ≠ «rav-nachman-b-yaakov») ↔ p = «rabbi-yose-b-yehudah» ∨ p = «rabbi-elazar-b-shimon» := by
  simp [acceptsTwo,pair]
  have h : «rabbi-yose-b-yehudah» ≠ «rav-nachman-b-yaakov» := by decide
  have g : «rabbi-elazar-b-shimon» ≠ «rav-nachman-b-yaakov» := by decide
  grind

theorem panel (n : Nat) :
    (acceptsTwo «rav-nachman-b-yaakov» ∧ 2 ≤ n ∧ ¬3 ≤ n) ↔ n = 2 := by simp [acceptsTwo]; omega

end Talmud.RefusalPairReport
