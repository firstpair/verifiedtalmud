import VerifiedTalmud.Catalog
/-! 20b:8–9. Shmuel said that one who lets blood and eats a bird, his heart flutters like a bird. The first flag marks bloodletting, the second the fluttering. It was a day his eyes hurt, when people do not eat fish. -/
namespace Talmud.FishOnTheDayHisEyesHurt
open Catalog

def paragraph8 : List String := ["אי", "הכי", "ציפרא", "נמי", "(לא)", "ניכול", "דאמר", "שמואל", "דמסוכר", "ואכל", "ציפרא", "פרח", "ליביה", "כציפרא", "ועוד", "תניא", "אין", "מקיזין", "דם", "לא", "על", "הדגים", "ולא", "על", "העופות", "ולא", "על", "בשר", "מליח"]
def paragraph9 : List String := ["אלא", "אמר", "רב", "פפא", "ביומא", "דכייבין", "ליה", "עיניה", "עסקינן", "דלא", "אכיל", "דגים"]

def words : List String := paragraph8 ++ paragraph9
abbrev birdAllowed (afterBloodletting heartFlutters : Bool) : Bool := !(afterBloodletting && heartFlutters)
abbrev eatsFish (bloodletting eyesHurt : Bool) : Bool := !bloodletting && !eyesHurt
abbrev warner : Person := «shmuel-(amora)»
abbrev answerer : Person := «rav-pappa»

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 2 = ["דאמר", "שמואל"]) else
  if p = «rav-pappa» then decide ((words.drop 30).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 11).take 3 = ["פרח", "ליביה", "כציפרא"]) ∧
    (warner = «shmuel-(amora)» ∧ birdAllowed true true = false ∧ birdAllowed false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 33).take 5 = ["ביומא", "דכייבין", "ליה", "עיניה", "עסקינן"]) ∧
    (answerer = «rav-pappa» ∧ eatsFish false true = false ∧ eatsFish false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FishOnTheDayHisEyesHurt
