import VerifiedTalmud.Catalog
/-! 102b:17–18. The flags mark that the buyer told the owner, and the witnesses, that he buys for himself. Without telling the owner nothing tells him that he sells to this buyer. It speaks of a buyer who told both the owner and the witnesses; then he acquires the field and the Exilarch cannot be made to sell it. -/
namespace Talmud.FieldBoughtInTheExilarchsName
open Catalog

def paragraph17 : List String := ["אמר", "מר", "הלוקח", "שדה", "בשם", "ריש", "גלותא", "אין", "כופין", "אותו", "ריש", "גלותא", "למכור", "מכלל", "דמקנא", "קניא", "ליה", "לימא", "פליגא", "דבני", "מערבא", "דאמרי", "וכי", "מי", "הודיעו", "לבעל", "חטין", "שיקנה", "חטין", "לבעל", "הבית"]
def paragraph18 : List String := ["אי", "משום", "הא", "לא", "קשיא", "כגון", "דאודעיה", "לבעל", "שדה", "ואודעינהו", "לסהדי"]

def words : List String := paragraph17 ++ paragraph18
abbrev buyerAcquires (informedOwner informedWitnesses : Bool) : Bool := informedOwner && informedWitnesses

theorem textualCase (w : Bool) :
    ((words.drop 22).take 9 = ["וכי", "מי", "הודיעו", "לבעל", "חטין", "שיקנה", "חטין", "לבעל", "הבית"]) ∧
    (buyerAcquires false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (i : Bool) :
    ((words.drop 36).take 6 = ["כגון", "דאודעיה", "לבעל", "שדה", "ואודעינהו", "לסהדי"]) ∧
    (buyerAcquires true true = true ∧ buyerAcquires i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.FieldBoughtInTheExilarchsName
