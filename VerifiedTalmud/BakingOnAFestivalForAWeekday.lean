import VerifiedTalmud.Catalog
/-! 46b:6–7. The first flag says the principle “since guests might come” is applied, the second that a joining of cooked foods was prepared. Without “since”, Rav Ḥisda permits it only because of the joining. The first flag says Torah law permits Shabbat needs on a Festival, the second that one prepared the joining. The Sages decreed against it lest people bake for weekdays, and required the joining as a marker. -/
namespace Talmud.BakingOnAFestivalForAWeekday
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "רבה", "לרב", "חסדא", "לדידך", "דאמרת", "לא", "אמרינן", "הואיל", "היאך", "אופין", "מיום", "טוב", "לשבת", "א\"ל", "משום", "עירובי", "תבשילין"]
def paragraph7 : List String := ["ומשום", "עירובי", "תבשילין", "שרינן", "איסורא", "דאורייתא", "אמר", "ליה", "מדאורייתא", "צורכי", "שבת", "נעשין", "בי\"ט", "ורבנן", "הוא", "דגזרו", "ביה", "גזירה", "שמא", "יאמרו", "אופין", "מי\"ט", "אף", "לחול", "וכיון", "דאצרכוה", "רבנן", "עירובי", "תבשילין", "אית", "ליה", "היכירא"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayBakeForShabbat (sinceView eruv : Bool) := sinceView || eruv
abbrev bakeForShabbat (torahPermits eruv : Bool) := torahPermits && eruv

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 3 = ["ליה", "רבה", "לרב"]) else
  if p = «rav-chisda» then decide ((words.drop 3).take 3 = ["לרב", "חסדא", "לדידך"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 10).take 5 = ["היאך", "אופין", "מיום", "טוב", "לשבת"]) ∧
    (mayBakeForShabbat false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 27).take 5 = ["מדאורייתא", "צורכי", "שבת", "נעשין", "בי\"ט"]) ∧
    (bakeForShabbat true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BakingOnAFestivalForAWeekday
