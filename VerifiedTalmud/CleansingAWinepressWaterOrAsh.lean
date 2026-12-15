import VerifiedTalmud.Catalog
/-! 74b:9. The first flag says the ruling follows Rav, the second that water is used (otherwise ash). Rav says with water and not with ash. With ash and not with water: under his view the result is the opposite of the water flag. -/
namespace Talmud.CleansingAWinepressWaterOrAsh
open Catalog

def words : List String := ["במה", "מנגבן", "רב", "אמר", "במים", "רבה", "בר", "בר", "חנה", "אמר", "באפר", "רב", "אמר", "במים", "במים", "ולא", "באפר", "רבה", "בר", "בר", "חנה", "אמר", "באפר", "באפר", "ולא", "במים", "אלא"]

abbrev cleanses (ravView water : Bool) : Bool := if ravView then water else !water

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["רב", "אמר"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 5).take 5 = ["רבה", "בר", "בר", "חנה", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 2).take 3 = ["רב", "אמר", "במים"]) ∧
    (cleanses true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 5).take 6 = ["רבה", "בר", "בר", "חנה", "אמר", "באפר"]) ∧
    (cleanses false w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CleansingAWinepressWaterOrAsh
