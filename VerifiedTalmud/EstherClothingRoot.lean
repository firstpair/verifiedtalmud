import VerifiedTalmud.Catalog
/-! 15a:16. Rabbi Elazar transmits Rabbi Ḥanina’s comparison. Test the inflected forms as written, ignoring cantillation and vowel points. Remove the two leading letters of the first form and the final letter of the second. This tests the textual correspondence, not the interpretation of kingship. -/
namespace Talmud.EstherClothingRoot
open Catalog

def words : List String := ["ויהי", "ביום", "השלישי", "ותלבש", "אסתר", "מלכות", "בגדי", "מלכות", "מיבעי", "ליה", "אמר", "רבי", "אלעזר", "אמר", "רבי", "חנינא", "מלמד", "שלבשתה", "רוח", "הקדש", "כתיב", "הכא", "ותלבש", "וכתיב", "התם", "(דברי", "הימים", "א", "יב,", "יט)", "ורוח", "לבשה", "את", "עמשי"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def estherVerb := letters (words.getD 3 "")
def spiritVerb := letters (words.getD 31 "")

def inPassage (p : Person) : Bool :=
  if p = «esther» then decide ((words.drop 4).take 1 = ["אסתר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 1 = ["אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 15).take 1 = ["חנינא"]) else
  false

theorem textualCase  :
    (inPassage «esther» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 3 = ["ותלבש", "אסתר", "מלכות"] ∧
     (words.drop 30).take 4 = ["ורוח", "לבשה", "את", "עמשי"]) ∧
    (estherVerb ≠ spiritVerb) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «esther» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 20).take 5 = ["כתיב", "הכא", "ותלבש", "וכתיב", "התם"]) ∧
    (estherVerb.drop 2 = spiritVerb.take 3 ∧ spiritVerb.take 3 = letters "לבש") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EstherClothingRoot
