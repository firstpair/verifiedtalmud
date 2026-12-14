import VerifiedTalmud.Catalog
/-! 106b:4. A true flag is the version that allows kiddush and havdala after tasting, which Rabba reports through Rav Naḥman. The second flag selects the lenient report of Shmuel. -/
namespace Talmud.TastedBeforeKiddush
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "אמר", "שמואל", "טעם", "אינו", "מקדש", "טעם", "אינו", "מבדיל", "ורבה", "אמר", "רב", "נחמן", "אמר", "שמואל", "טעם", "מקדש", "וטעם", "מבדיל"]

def reports (mayRecite : Bool) : Person := if mayRecite then «rabbah-b-nachmani» else «rav-yosef-b-chiyya»
abbrev mayRecite (tasted lenientReport : Bool) := !tasted || lenientReport

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 4 = ["אמר", "שמואל", "טעם", "אינו"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 2 = ["ורבה", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 6 = ["טעם", "אינו", "מקדש", "טעם", "אינו", "מבדיל"]) ∧
    (reports false = «rav-yosef-b-chiyya» ∧ reports true = «rabbah-b-nachmani») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 4 = ["טעם", "מקדש", "וטעם", "מבדיל"]) ∧
    (mayRecite true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TastedBeforeKiddush
