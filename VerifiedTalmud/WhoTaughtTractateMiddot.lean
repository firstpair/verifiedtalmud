import VerifiedTalmud.Catalog
/-! 16a:1. The flags mark an eastern and a northern corner. The southeast chamber held the shewbread work, the northeast held the altar stones the Hasmoneans hid after gentile kings defiled them, the northwest led to immersion. The flags mark that two sources share one tanna and that they place the chamber alike. Rav Huna says tractate Middot is by Rabbi Eliezer ben Ya’akov, so differing locations no longer contradict. Rabbi Eliezer ben Ya’akov (written ר"א בן יעקב) is left unnamed: the catalog has two identical entries for him. -/
namespace Talmud.WhoTaughtTractateMiddot
open Catalog

def words : List String := ["דרומית", "מזרחית", "היא", "לשכה", "שהיו", "עושין", "בה", "לחם", "הפנים", "מזרחית", "צפונית", "בה", "גנזו", "בית", "חשמונאי", "אבני", "מזבח", "ששקצום", "מלכי", "עובדי", "כוכבים", "צפונית", "מערבית", "בה", "יורדין", "לבית", "הטבילה", "אמר", "רב", "הונא", "מאן", "תנא", "מדות", "ר\"א", "בן", "יעקב", "היא"]

abbrev cornerUse (east north : Bool) : String := if east && north then "altar stones" else if east then "shewbread" else if north then "immersion" else "lambs"
abbrev consistent (sameTanna sameLocation : Bool) : Bool := !sameTanna || sameLocation

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 27).take 4 = ["אמר", "רב", "הונא", "מאן"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 15).take 6 = ["אבני", "מזבח", "ששקצום", "מלכי", "עובדי", "כוכבים"]) ∧
    (cornerUse true true = "altar stones" ∧ cornerUse true false = "shewbread" ∧ cornerUse false true = "immersion") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 30).take 3 = ["מאן", "תנא", "מדות"]) ∧
    (consistent false false = true ∧ consistent true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoTaughtTractateMiddot
