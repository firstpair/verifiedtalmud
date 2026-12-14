import VerifiedTalmud.Catalog
/-! 63b:4. The flags mark marriage and the verse’s “finds good”. Proverbs 18:22 ties finding a wife to obtaining favour from the Lord, so marriage brings it. The flags mark the custom of the West and a man who has married. They asked: matza, “finds a wife, finds good”, or motze, “I find more bitter than death the woman”. -/
namespace Talmud.MatzaOrMotzeForTheGroom
open Catalog

def words : List String := ["אמר", "רבי", "חמא", "בר", "חנינא", "כיון", "שנשא", "אדם", "אשה", "עונותיו", "מתפקקין", "שנאמר", "(משלי", "יח,", "כב)", "מצא", "אשה", "מצא", "טוב", "ויפק", "רצון", "מה'", "במערבא", "כי", "נסיב", "אינש", "איתתא", "אמרי", "ליה", "הכי", "מצא", "או", "מוצא", "מצא", "דכתיב", "מצא", "אשה", "מצא", "טוב", "מוצא", "דכתיב", "ומוצא", "אני", "מר", "ממות", "את", "האשה"]

abbrev sinsCrumble (married findsGood : Bool) := married && findsGood
abbrev askedMatza (inTheWest married : Bool) := inTheWest && married

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 4 = ["רבי", "חמא", "בר", "חנינא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 5).take 6 = ["כיון", "שנשא", "אדם", "אשה", "עונותיו", "מתפקקין"]) ∧
    (sinsCrumble true true = true ∧ sinsCrumble false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 22).take 11 = ["במערבא", "כי", "נסיב", "אינש", "איתתא", "אמרי", "ליה", "הכי", "מצא", "או", "מוצא"]) ∧
    (askedMatza true true = true ∧ askedMatza false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MatzaOrMotzeForTheGroom
