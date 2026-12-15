import VerifiedTalmud.Catalog
/-! 7a:6–7. The first flag marks that designation takes effect, the second that intimation counts. A second building said and this becomes a bathroom only if both hold. Ravina is not named because the catalog does not settle which Ravina. The flags are as before. If designation does not work, no intimation helps. -/
namespace Talmud.IntimationForTheBathroom
open Catalog

def paragraph6 : List String := ["בעי", "רבינא", "יש", "יד", "לבית", "הכסא", "או", "לא", "היכי", "דמי", "אילימא", "דאמר", "הדין", "ביתא", "ליהוי", "בית", "הכסא", "והדין", "נמי", "ההוא", "בית", "הכסא", "נמי", "הוה", "אלא", "כגון", "דאמר", "והדין", "ולא", "אמר", "נמי", "מאי", "הדין", "דאמר", "והדין", "נמי", "בית", "הכסא", "או", "דלמא", "מאי", "והדין", "לתשמישא", "בעלמא", "קאמר"]
def paragraph7 : List String := ["מכלל", "דפשיטא", "ליה", "לרבינא", "דיש", "זימון", "לבית", "הכסא", "והא", "מיבעיא", "ליה", "לרבינא", "הזמינו", "לבית", "הכסא", "מהו", "הזמינו", "לבית", "המרחץ", "מהו", "זימון", "מועיל", "או", "אין", "זימון", "מועיל"]

def words : List String := paragraph6 ++ paragraph7
abbrev bathroomStatus (designationWorks intimation : Bool) : Bool := designationWorks && intimation

theorem textualCase (i : Bool) :
    ((words.drop 2).take 6 = ["יש", "יד", "לבית", "הכסא", "או", "לא"]) ∧
    (bathroomStatus true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 65).take 6 = ["זימון", "מועיל", "או", "אין", "זימון", "מועיל"]) ∧
    (bathroomStatus false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IntimationForTheBathroom
