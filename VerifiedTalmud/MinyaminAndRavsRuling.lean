import VerifiedTalmud.Catalog
/-! 65a:8–9. The second flag is his assumption that Rav draws no distinction. Minyamin Saksana’a has no catalog entry. He died on the way, and Shmuel applied to Rav the verse that no wrong befalls the righteous. -/
namespace Talmud.MinyaminAndRavsRuling
open Catalog

def paragraph8 : List String := ["מנימין", "סקסנאה", "הוה", "שקיל", "ואזיל", "לאתריה", "דשמואל", "סבר", "למעבד", "עובדא", "כוותיה", "דרב", "אפילו", "ראתה", "אמר", "לא", "פליג", "רב", "בין", "ראתה", "בין", "לא", "ראתה"]
def paragraph9 : List String := ["קדים", "שכיב", "באורחא", "קרי", "שמואל", "עליה", "דרב", "(משלי", "יב,", "כא)", "לא", "יאונה", "לצדיק", "כל", "און"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitted (sawBlood noDistinction : Bool) := !sawBlood || noDistinction
abbrev rulingGiven (intended diedFirst : Bool) := intended && !diedFirst

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["לאתריה", "דשמואל"]) else
  if p = «rav» then decide ((words.drop 10).take 2 = ["כוותיה", "דרב"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 8 = ["לא", "פליג", "רב", "בין", "ראתה", "בין", "לא", "ראתה"]) ∧
    (permitted true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 3 = ["קדים", "שכיב", "באורחא"]) ∧
    (rulingGiven i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.MinyaminAndRavsRuling
