import VerifiedTalmud.Catalog
/-! 105a:5–7. The verse requires “and afterward he may enter the camp”, which is impossible in the case as read; so Rabbi Elazar must mean holding it with a stick. Rabbi Elazar is taken as the Amora rabbi-elazar-b-pedat. The one who sends the goat, burns or carries them out defiles garments; the animals themselves do not. -/
namespace Talmud.RavinaOnEnteringTheCamp
open Catalog

def paragraph5 : List String := ["אמר", "רבינא", "ותסברא", "הא", "בעינא", "(ויקרא", "יד,", "ח)", "ואחר", "יבא", "אל", "המחנה", "וליכא"]
def paragraph6 : List String := ["אלא", "רבי", "אלעזר", "היכי", "בעי", "לה", "כגון", "דנקיטי", "לה", "בבקולסי"]
def paragraph7 : List String := ["ת\"ר", "פרים", "ופרה", "ושעיר", "המשתלח", "המשלח", "השורפן", "והמוציאן", "מטמא", "בגדים", "והן", "עצמן", "אין", "מטמאין", "בגדים", "אבל", "מטמאין", "אוכלין", "ומשקין", "דברי", "ר\"מ", "וחכ\"א", "פרה", "ופרים", "מטמאין", "אוכלין", "ומשקין", "שעיר", "המשתלח", "אינו", "מטמא", "שהוא", "חי", "והחי", "אינו", "מטמא", "אוכלין", "ומשקין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev objectionHolds (verseRequiresEntry entryPossible : Bool) := verseRequiresEntry && !entryPossible
abbrev defilesGarments (handler isTheAnimal : Bool) := handler && !isTheAnimal

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 14).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבינא", "ותסברא", "הא", "בעינא"]) ∧
    (objectionHolds true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 28).take 10 = ["המשלח", "השורפן", "והמוציאן", "מטמא", "בגדים", "והן", "עצמן", "אין", "מטמאין", "בגדים"]) ∧
    (defilesGarments h true = false ∧ defilesGarments true false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RavinaOnEnteringTheCamp
