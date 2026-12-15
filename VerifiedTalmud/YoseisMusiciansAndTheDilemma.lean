import VerifiedTalmud.Catalog
/-! 51a:3. Coordinates record permission for slaves, the Israelites under discussion and Levites. The vocal hypothesis admits even slaves. The instrumental hypothesis excludes Israelites. Neither prediction admits these Israelites while excluding slaves, which is the difficulty raised about Yosei. -/
namespace Talmud.YoseisMusiciansAndTheDilemma
open Catalog

def words : List String := ["ותסברא", "רבי", "יוסי", "מאי", "קסבר", "אי", "קסבר", "עיקר", "שירה", "בפה", "אפילו", "עבדים", "נמי", "אי", "קסבר", "עיקר", "שירה", "בכלי", "לוים", "אין", "ישראלים", "לא"]

abbrev players (vocal : Bool) := (vocal,vocal,true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 8 = ["אי", "קסבר", "עיקר", "שירה", "בפה", "אפילו", "עבדים", "נמי"]) ∧
    (players true = (true,true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 9 = ["אי", "קסבר", "עיקר", "שירה", "בכלי", "לוים", "אין", "ישראלים", "לא"]) ∧
    (players false = (false,false,true) ∧ players v ≠ (false,true,true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.YoseisMusiciansAndTheDilemma
