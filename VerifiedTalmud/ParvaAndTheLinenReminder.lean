import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35a:1–2. Isolate the personal name and the designation of the sorcerer in the answer. Count the linen term in the three positions. Leave Rav Kahana’s numbered identity unresolved. -/
namespace Talmud.ParvaAndTheLinenReminder
open Catalog

def paragraph1 : List String := ["גמ׳", "מאי", "פרוה", "אמר", "רב", "יוסף", "פרוה", "אמגושא"]
def paragraph2 : List String := ["פרסו", "סדין", "של", "בוץ", "מאי", "שנא", "של", "בוץ", "אמר", "רב", "כהנא", "כדי", "שיכיר", "שעבודת", "היום", "בבגדי", "בוץ"]

def words : List String := paragraph1 ++ paragraph2
abbrev explanation := paragraph1.drop 6
abbrev linenMentions := paragraph2.filter (· == "בוץ")

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 4).take 2 = ["רב", "יוסף"]) else
  if p = «parva-sorcerer» then decide ((words.drop 6).take 1 = ["פרוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «parva-sorcerer» = true ∧
     (words.drop 3).take 5 = ["אמר", "רב", "יוסף", "פרוה", "אמגושא"]) ∧
    (explanation = ["פרוה","אמגושא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «parva-sorcerer» = true ∧
     (words.drop 8).take 4 = ["פרסו", "סדין", "של", "בוץ"] ∧
     (words.drop 19).take 6 = ["כדי", "שיכיר", "שעבודת", "היום", "בבגדי", "בוץ"]) ∧
    (linenMentions.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParvaAndTheLinenReminder
