import VerifiedTalmud.Catalog
/-! 65b:11. The first flag marks cracked grapes; the second marks wheat with slits. Rinsing permits only what is neither. Wheat with its slits is treated like cracked grapes, so either flag forbids it. -/
namespace Talmud.WheatSlitsCountAsCracked
open Catalog

def words : List String := ["תנן", "יין", "נסך", "שנפל", "ע\"ג", "ענבים", "ידיחן", "והן", "מותרות", "ואם", "היו", "מבוקעות", "אסורות", "מבוקעות", "אין", "שאין", "מבוקעות", "לא", "אמר", "רב", "פפא", "שאני", "חיטי", "הואיל", "ואגב", "צירייהו", "כמבוקעות", "דמיין"]

abbrev rinseSuffices (cracked slitWheat : Bool) := !cracked && !slitWheat

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 19).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 5 = ["מבוקעות", "אין", "שאין", "מבוקעות", "לא"]) ∧
    (rinseSuffices c w = true ↔ (c = false ∧ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 21).take 7 = ["שאני", "חיטי", "הואיל", "ואגב", "צירייהו", "כמבוקעות", "דמיין"]) ∧
    (rinseSuffices false true = false ∧ rinseSuffices true false = false ∧ rinseSuffices false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WheatSlitsCountAsCracked
