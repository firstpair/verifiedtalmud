import VerifiedTalmud.Catalog
/-! 61a:6–7. The right shoe first, then the left. The first flag is putting on the right shoe first; the second that Rabbi Yoḥanan’s contrary ruling is also before us. Since the baraita says one thing and Rabbi Yoḥanan another, whoever follows either has acted properly. -/
namespace Talmud.RightShoeFirstEitherWay
open Catalog

def paragraph6 : List String := ["מיתיבי", "כשהוא", "נועל", "נועל", "של", "ימין", "ואחר", "כך", "נועל", "של", "שמאל"]
def paragraph7 : List String := ["אמר", "רב", "יוסף", "השתא", "דתניא", "הכי", "ואמר", "רבי", "יוחנן", "הכי", "דעבד", "הכי", "עבד", "ודעבד", "הכי", "עבד"]

def words : List String := paragraph6 ++ paragraph7
abbrev acceptable (rightFirst bothRulings : Bool) := bothRulings || rightFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 3 = ["ואמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 10 = ["כשהוא", "נועל", "נועל", "של", "ימין", "ואחר", "כך", "נועל", "של", "שמאל"]) ∧
    (acceptable r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["דעבד", "הכי", "עבד", "ודעבד", "הכי", "עבד"]) ∧
    (acceptable r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RightShoeFirstEitherWay
