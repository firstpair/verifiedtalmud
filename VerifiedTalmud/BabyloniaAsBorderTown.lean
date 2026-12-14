import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 45a:15–16. The first flag marks a town near the border, the second an attack aimed at lives. Rav Naḥman gives Babylonia the status of a border town, explained as Neharde’a. Away from the border only a threat to life permits going out. The verse about Keilah, expounded by Rabbi Dostai of Biri, speaks of raids on the threshing floors. -/
namespace Talmud.BabyloniaAsBorderTown
open Catalog

def paragraph15 : List String := ["אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "ובבל", "כעיר", "הסמוכה", "לספר", "דמיא", "ותרגומא", "נהרדעא"]
def paragraph16 : List String := ["דרש", "רבי", "דוסתאי", "דמן", "בירי", "מאי", "דכתיב", "(שמואל", "א", "כג,", "א)", "ויגידו", "לדוד", "לאמר", "הנה", "פלשתים", "נלחמים", "בקעילה", "והמה", "שוסים", "את", "הגרנות"]

def words : List String := paragraph15 ++ paragraph16
abbrev goOutArmed (border lives : Bool) := border || lives

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 2).take 3 = ["יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 1 = ["נחמן"]) else
  if p = «rabbi-dostai-of-biri» then decide ((words.drop 17).take 3 = ["דוסתאי", "דמן", "בירי"]) else
  if p = «king-david» then decide ((words.drop 27).take 1 = ["לדוד"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-dostai-of-biri» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 8).take 5 = ["ובבל", "כעיר", "הסמוכה", "לספר", "דמיא"]) ∧
    (goOutArmed true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-dostai-of-biri» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 29).take 8 = ["הנה", "פלשתים", "נלחמים", "בקעילה", "והמה", "שוסים", "את", "הגרנות"]) ∧
    (goOutArmed false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BabyloniaAsBorderTown
