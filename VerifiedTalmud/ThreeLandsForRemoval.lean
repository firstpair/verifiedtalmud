import VerifiedTalmud.Catalog
/-! 52b:2–4. There are three lands, Judea, Transjordan and the Galilee, with three regions in each; one eats in each land until the last of that land is gone. Lands are numbered 0 Judea and 2 the Galilee. An animal of Judea does not grow on Galilean fruit, so produce counts only for the animals of its own land; Rav Ḥama bar Ukva derives this in Rabbi Yosei bar Ḥanina’s name from “for your animals and the beasts in your land”. -/
namespace Talmud.ThreeLandsForRemoval
open Catalog

def paragraph2 : List String := ["תנן", "התם", "שלש", "ארצות", "לביעור", "יהודה", "ועבר", "הירדן", "וגליל", "ושלש", "ארצות", "בכל", "אחת", "ואחת", "ולמה", "אמרו", "שלש", "ארצות", "לביעור", "שיהיו", "אוכלין", "בכל", "אחת", "ואחת", "עד", "שיכלה", "האחרון", "שבה"]
def paragraph3 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "חמא", "בר", "עוקבא", "א\"ר", "יוסי", "בר", "חנינא", "אמר", "קרא", "(ויקרא", "כה,", "ז)", "ולבהמתך", "ולחיה", "אשר", "בארצך", "כל", "זמן", "שחיה", "אוכלת", "מן", "השדה", "האכל", "לבהמה", "שבבית", "כלה", "לחיה", "אשר", "בשדה", "כלה", "לבהמתך", "מן", "הבית"]
def paragraph4 : List String := ["וגמירי", "דאין", "חיה", "שביהודה", "גדילה", "על", "פירות", "שבגליל", "ואין", "חיה", "שבגליל", "גדילה", "על", "פירות", "שביהודה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev regionsFor (lands perLand : Nat) : Nat := lands * perLand
abbrev feedsOn (animalLand fruitLand : Nat) : Bool := animalLand == fruitLand

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 32).take 4 = ["רב", "חמא", "בר", "עוקבא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 37).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 19).take 8 = ["שיהיו", "אוכלין", "בכל", "אחת", "ואחת", "עד", "שיכלה", "האחרון"]) ∧
    (regionsFor 3 3 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 68).take 6 = ["חיה", "שביהודה", "גדילה", "על", "פירות", "שבגליל"]) ∧
    (feedsOn 0 2 = false ∧ feedsOn 0 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeLandsForRemoval
