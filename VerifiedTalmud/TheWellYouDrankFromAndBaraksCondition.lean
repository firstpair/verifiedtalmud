import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:15–16. The first flag says one benefited from the nation (as Israel lived in Egypt), the second that it is kin (as Edom is Israel’s brother). Rabba bar Mari cites the verse forbidding Israel to abhor the Edomite and the Egyptian: either reason forbids it. The flags say that each party carries the load. Rabba bar Mari cites Barak, who would go to battle only if Deborah went with him: the load is lifted only when both lift. -/
namespace Talmud.TheWellYouDrankFromAndBaraksCondition
open Catalog

def paragraph15 : List String := ["אמר", "ליה", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "בירא", "דשתית", "מיניה", "לא", "תשדי", "ביה", "קלא", "א\"ל", "דכתיב", "(דברים", "כג,", "ח)", "לא", "תתעב", "אדומי", "כי", "אחיך", "הוא", "ולא", "תתעב", "מצרי", "כי", "גר", "היית", "בארצו"]
def paragraph16 : List String := ["אמר", "ליה", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "אי", "דלית", "דורא", "דלינא", "ואי", "לא", "לא", "דלינא", "אמר", "ליה", "דכתיב", "(שופטים", "ד,", "ח)", "ויאמר", "אליה", "ברק", "אם", "תלכי", "עמי", "והלכתי", "ואם", "לא", "תלכי", "עמי", "לא", "אלך"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayAbhor (drankFrom kin : Bool) : Bool := !drankFrom && !kin
abbrev loadLifted (mine yours : Bool) : Bool := mine && yours

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רבא", "לרבה"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 3).take 3 = ["לרבה", "בר", "מרי"]) else
  if p = «barak» then decide ((words.drop 61).take 3 = ["ויאמר", "אליה", "ברק"]) else
  false

theorem textualCase (d k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «barak» = true ∧
     (words.drop 23).take 13 = ["לא", "תתעב", "אדומי", "כי", "אחיך", "הוא", "ולא", "תתעב", "מצרי", "כי", "גר", "היית", "בארצו"]) ∧
    (mayAbhor d true = false ∧ mayAbhor true k = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases k <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «barak» = true ∧
     (words.drop 64).take 10 = ["אם", "תלכי", "עמי", "והלכתי", "ואם", "לא", "תלכי", "עמי", "לא", "אלך"]) ∧
    (loadLifted true false = false ∧ loadLifted true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWellYouDrankFromAndBaraksCondition
