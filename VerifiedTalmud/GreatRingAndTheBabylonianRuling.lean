import VerifiedTalmud.Catalog
/-! 18b:3–4. The first flag marks a cut inside a ring of the windpipe, the second the large upper ring. The flags record that he comes from the place of Rav and Shmuel and whether the report of their ruling is reliable. He answers that it came through Yosef bar Ḥiyya, who learned from everyone. -/
namespace Talmud.GreatRingAndTheBabylonianRuling
open Catalog

def paragraph3 : List String := ["והא", "לא", "אמר", "קאמרי", "הכי", "קאמר", "הלכה", "כמותו", "בטבעת", "הגדולה", "ואין", "הלכה", "כמותו", "בשאר", "טבעות"]
def paragraph4 : List String := ["כי", "סליק", "רבי", "זירא", "אכל", "מוגרמת", "דרב", "ושמואל", "אמרי", "ליה", "לאו", "מאתריה", "דרב", "ושמואל", "את", "אמר", "להו", "מאן", "אמרה", "יוסף", "בר", "חייא", "יוסף", "בר", "חייא", "מכולי", "עלמא", "גמיר"]

def words : List String := paragraph3 ++ paragraph4
abbrev validCut (withinRing greatRing : Bool) := withinRing && greatRing
abbrev mayEat (babylonianRule sourceReliable : Bool) := !(babylonianRule && sourceReliable)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 18).take 2 = ["זירא", "אכל"]) else
  if p = «rav» then decide ((words.drop 20).take 2 = ["מוגרמת", "דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 2 = ["ושמואל", "אמרי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 34).take 3 = ["יוסף", "בר", "חייא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 9 = ["הלכה", "כמותו", "בטבעת", "הגדולה", "ואין", "הלכה", "כמותו", "בשאר", "טבעות"]) ∧
    (validCut true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 37).take 6 = ["יוסף", "בר", "חייא", "מכולי", "עלמא", "גמיר"]) ∧
    (mayEat true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GreatRingAndTheBabylonianRuling
