import VerifiedTalmud.Catalog
/-! 85b:12–13. Blessing 1 is “who makes the wind blow”, 2 “who brings down the rain”, 3 “who revives the dead”. The first two were answered at once, and the world shook as he came to the third. Elijah was struck with sixty fiery lashes, then came down as a fiery bear to distract the congregation. -/
namespace Talmud.WindRainAndTheFieryBear
open Catalog

def paragraph12 : List String := ["א\"ל", "ויש", "דוגמתן", "בעולם", "הזה", "אמר", "ליה", "איכא", "ר'", "חייא", "ובניו", "גזר", "רבי", "תעניתא", "אחתינהו", "לר'", "חייא", "ובניו", "אמר", "משיב", "הרוח", "ונשבה", "זיקא", "אמר", "מוריד", "הגשם", "ואתא", "מיטרא", "כי", "מטא", "למימר", "מחיה", "המתים", "רגש", "עלמא"]
def paragraph13 : List String := ["אמרי", "ברקיעא", "מאן", "גלי", "רזיא", "בעלמא", "אמרי", "אליהו", "אתיוהו", "לאליהו", "מחיוהו", "שתין", "פולסי", "דנורא", "אתא", "אידמי", "להו", "כדובא", "דנורא", "על", "בינייהו", "וטרדינהו"]

def words : List String := paragraph12 ++ paragraph13
abbrev answered (blessing : Nat) : Bool := blessing < 3
abbrev lashes : Nat := 60

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 8).take 2 = ["ר'", "חייא"]) else
  if p = «rabi» then decide ((words.drop 11).take 2 = ["גזר", "רבי"]) else
  if p = «elijah» then decide ((words.drop 42).take 1 = ["אליהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 18).take 5 = ["אמר", "משיב", "הרוח", "ונשבה", "זיקא"]) ∧
    (answered 1 = true ∧ answered 2 = true ∧ answered 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 45).take 4 = ["מחיוהו", "שתין", "פולסי", "דנורא"]) ∧
    (lashes = 60) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WindRainAndTheFieryBear
