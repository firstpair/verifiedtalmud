import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SmallOvenRemnant
open Catalog

/- SOURCE: Chullin 124a:7–9.
MODELING: Compare Meir's four-handbreadth remnant with the Sages' majority rule for a small oven. Use integral handbreadths and actual remnants no larger than the original. -/

def fixed (p : Person) (leftOver : Nat) := p=«rabbi-meir» ∧ 4≤leftOver

def majority (whole : Nat) (leftOver : Nat) := whole<2*leftOver

def attribution9 : List String := ["וכמה", "כל", "שהוא", "אמרי", "דבי", "רבי", "ינאי", "טפח", "שכן", "עושים", "תנורים", "בנות", "טפח"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((attribution9.drop 4).take 3 = ["דבי", "רבי", "ינאי"]) else
  false

theorem belowFour (whole : Nat) (leftOver : Nat) : (participant «rabbi-yannai» = true) ∧
    (majority whole leftOver → ¬fixed «rabbi-meir» leftOver → whole≤5) := by
  refine ⟨by decide, ?_⟩
  unfold fixed majority at *
  grind

theorem reverseSeparation (whole : Nat) (leftOver : Nat) : (participant «rabbi-yannai» = true) ∧
    (fixed «rabbi-meir» leftOver → ¬majority whole leftOver → 8≤whole) := by
  refine ⟨by decide, ?_⟩
  unfold fixed majority at *
  grind

end Talmud.SmallOvenRemnant
