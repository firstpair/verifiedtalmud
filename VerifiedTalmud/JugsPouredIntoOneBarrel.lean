import VerifiedTalmud.Catalog
/-! 71b:4–6. The first flag marks partners who each poured from their own jug, the second acceptance of retroactive clarification. Poured wine is valid for all; for a jointly bought barrel it depends on retroactive clarification, the subject of the dispute. The first flag marks the view that one may rely on the merging of the alleyway, the second a proper eiruv of the courtyards. Rabbi Eliezer ben Taddai (written in abbreviation, so not named here) does not rely on the merger; the Rabbis do. -/
namespace Talmud.JugsPouredIntoOneBarrel
open Catalog

def paragraph4 : List String := ["אמר", "רבה", "זה", "בא", "בלגינו", "ושפך", "וזה", "בא", "בלגינו", "ושפך", "כולי", "עלמא", "לא", "פליגי", "דהוי", "עירוב"]
def paragraph5 : List String := ["כי", "פליגי", "כגון", "שלקחו", "חבית", "של", "יין", "בשותפות", "ר\"א", "בן", "תדאי", "סבר", "אין", "ברירה", "ורבנן", "סברי", "יש", "ברירה"]
def paragraph6 : List String := ["רב", "יוסף", "אמר", "ר\"א", "בן", "תדאי", "ורבנן", "בסומכין", "על", "שיתוף", "במקום", "עירוב", "קמיפלגי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev validEiruv (pouredOwn retroactiveChoice : Bool) := pouredOwn || retroactiveChoice
abbrev courtyardPermitted (relyOnMerger hasEiruv : Bool) := hasEiruv || relyOnMerger

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 4 = ["אמר", "רבה", "זה", "בא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 34).take 3 = ["רב", "יוסף", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 8 = ["זה", "בא", "בלגינו", "ושפך", "וזה", "בא", "בלגינו", "ושפך"]) ∧
    (validEiruv true b = true ∧ validEiruv false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 41).take 6 = ["בסומכין", "על", "שיתוף", "במקום", "עירוב", "קמיפלגי"]) ∧
    (courtyardPermitted r true = true ∧ courtyardPermitted false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.JugsPouredIntoOneBarrel
