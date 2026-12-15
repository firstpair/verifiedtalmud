import VerifiedTalmud.Catalog
/-! 26a:9. The first flag marks wool that appears level with the shearing, the second wool of a firstborn. Rav Naḥman bar Yitzḥak cites the mishna: wool seen with the shearing is permitted. The flags are as before. Wool of the firstborn not seen with the shearing is forbidden; wool of another animal is not in question. -/
namespace Talmud.DanglingWoolOfTheFirstborn
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מתניתין", "נמי", "דיקא", "דתנן", "צמר", "המדולדל", "בבכור", "את", "שנראה", "עם", "הגיזה", "מותר", "ואת", "שאינו", "נראה", "אסור"]

abbrev permittedWool (visibleWithShearing fromFirstborn : Bool) : Bool := visibleWithShearing || !fromFirstborn

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 12).take 5 = ["את", "שנראה", "עם", "הגיזה", "מותר"]) ∧
    (permittedWool true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 17).take 4 = ["ואת", "שאינו", "נראה", "אסור"]) ∧
    (permittedWool false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DanglingWoolOfTheFirstborn
