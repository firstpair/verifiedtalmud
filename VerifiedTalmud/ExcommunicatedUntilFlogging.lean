import VerifiedTalmud.Catalog
/-! 41a:7–8. The first flag marks a duty owed by rabbinic law, the second Rabbi Yose’s view. The Rabbis who disagree with Rabbi Yose do not seize property for a rabbinic duty. Count the days of excommunication and mark that he still refuses. He is excommunicated until the time of flogging comes, then flogged and released; the thirty days are the English’s gloss, assumed here. -/
namespace Talmud.ExcommunicatedUntilFlogging
open Catalog

def paragraph7 : List String := ["ולרבנן", "דפליגי", "עליה", "דרבי", "יוסי", "דאמרו", "בדרבנן", "לא", "נחתינן", "לנכסיה", "מאי", "עבדינן", "ליה", "משמתינן", "ליה"]
def paragraph8 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "האי", "נקטיה", "בכובסיה", "דנשבקיה", "לגלימיה", "הוא", "אלא", "מאי", "עבדינן", "ליה", "אמר", "ליה", "משמתינן", "ליה", "עד", "דמטי", "זמן", "נגדיה", "ונגדינן", "ליה", "ושבקינן", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev seizeProperty (rabbinicDebt yoseView : Bool) := !rabbinicDebt || yoseView
abbrev flogNow (daysExcommunicated : Nat) (refuses : Bool) : Bool := decide (daysExcommunicated ≥ 30) && refuses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 3 = ["דרבי", "יוסי", "דאמרו"]) else
  if p = «ravina-(i)» then decide ((words.drop 15).take 3 = ["אמר", "ליה", "רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 18).take 3 = ["לרב", "אשי", "האי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["בדרבנן", "לא", "נחתינן", "לנכסיה"]) ∧
    (seizeProperty true false = false ∧ seizeProperty true true = true ∧ seizeProperty false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 32).take 10 = ["משמתינן", "ליה", "עד", "דמטי", "זמן", "נגדיה", "ונגדינן", "ליה", "ושבקינן", "ליה"]) ∧
    (flogNow 30 true = true ∧ flogNow 29 true = false ∧ flogNow 30 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExcommunicatedUntilFlogging
