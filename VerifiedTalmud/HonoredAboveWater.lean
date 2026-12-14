import VerifiedTalmud.Catalog
/-! 43b:17. A true flag marks a figure placed above the waterline of the vessel. Shmuel treats both positions as degraded and reserves honor for ornaments. -/
namespace Talmud.HonoredAboveWater
open Catalog

def words : List String := ["אמר", "רב", "מכובדין", "למעלה", "מן", "המים", "מבוזין", "למטה", "מן", "המים", "ושמואל", "אמר", "אלו", "ואלו", "מבוזין", "הן", "אלא", "אלו", "הן", "מכובדין", "שעל", "השירין", "ועל", "הנזמים", "ועל", "הטבעות"]

abbrev ravHonored (above : Bool) := above
abbrev shmuelHonored (_above : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["ושמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 8 = ["מכובדין", "למעלה", "מן", "המים", "מבוזין", "למטה", "מן", "המים"]) ∧
    (ravHonored a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 4 = ["אלו", "ואלו", "מבוזין", "הן"]) ∧
    (ravHonored a ≠ shmuelHonored a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HonoredAboveWater
