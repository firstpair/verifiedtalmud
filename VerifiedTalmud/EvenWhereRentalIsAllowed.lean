import VerifiedTalmud.Catalog
/-! 21a:14. Compare the land of Israel with a place where renting a house is allowed. The qualification has a geographical contrast in Rabbi Meir’s view. In the continuation Rabbi Yose allows house rental in all the compared locations. The anonymous qualification is consequently attributed to Rabbi Meir. Other restrictions on use remain separate. -/
namespace Talmud.EvenWhereRentalIsAllowed
open Catalog

def words : List String := ["אף", "במקום", "שאמרו", "להשכיר:", "מכלל", "דאיכא", "דוכתא", "דלא", "מוגרי"]
def context21bp1 : List String := ["וסתמא", "כרבי", "מאיר", "דאי", "ר'", "יוסי", "בכל", "דוכתא", "מוגרי:"]


def rentHouse (yose inLand : Bool) := yose || !inLand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context21bp1.drop 1).take 2 = ["כרבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context21bp1.drop 5).take 4 = ["יוסי", "בכל", "דוכתא", "מוגרי:"]) else
  false

theorem limited (land : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["אף", "במקום", "שאמרו", "להשכיר:"]) ∧
    (rentHouse false land = false ↔ land = true) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

theorem attribution :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 5 = ["מכלל", "דאיכא", "דוכתא", "דלא", "מוגרי"]) ∧
    (rentHouse true true = rentHouse true false ∧ rentHouse false true ≠ rentHouse false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenWhereRentalIsAllowed
