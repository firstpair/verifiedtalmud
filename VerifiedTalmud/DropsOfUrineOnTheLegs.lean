import VerifiedTalmud.Catalog
/-! 30a:1. The first flag records drops of urine on his legs, the second that he brushed them off. With drops on his legs he may go out only once he has brushed them off. He appears to have a severed organ, and people would cast suspicion on his children; without drops there is no concern. -/
namespace Talmud.DropsOfUrineOnTheLegs
open Catalog

def words : List String := ["מצוה", "לשפשף", "מסייע", "ליה", "לרבי", "אמי", "דאמר", "רבי", "אמי", "אסור", "לאדם", "שיצא", "בניצוצות", "שעל", "גבי", "רגליו", "מפני", "שנראה", "ככרות", "שפכה", "ומוציא", "לעז", "על", "בניו", "שהן", "ממזרים"]

abbrev mayGoOut (dropsOnLegs brushed : Bool) := !dropsOnLegs || brushed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 4).take 3 = ["לרבי", "אמי", "דאמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 9).take 7 = ["אסור", "לאדם", "שיצא", "בניצוצות", "שעל", "גבי", "רגליו"]) ∧
    (mayGoOut true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 20).take 6 = ["ומוציא", "לעז", "על", "בניו", "שהן", "ממזרים"]) ∧
    (mayGoOut true false = false ∧ mayGoOut false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DropsOfUrineOnTheLegs
