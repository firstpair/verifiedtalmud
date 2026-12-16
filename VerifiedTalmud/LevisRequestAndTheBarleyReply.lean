import VerifiedTalmud.Catalog
/-! 51b:11. The three entries identify the money sent, the animal sought and the grain sent back with the money. The explanation repeats the barley and refers back to the donkey with a prefixed particle. Feed accounts for the stride. -/
namespace Talmud.LevisRequestAndTheBarleyReply
open Catalog

def words : List String := ["לוי", "שדר", "זוזי", "לבי", "חוזאי", "למיזבן", "ליה", "חמרא", "לובא", "צרו", "שדרו", "ליה", "שערי", "למימר", "דניגרי", "דחמרא", "שערי"]

abbrev exchange115 := (words[2]!,words[7]!,words[12]!)

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 1 = ["לוי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 9 = ["לוי", "שדר", "זוזי", "לבי", "חוזאי", "למיזבן", "ליה", "חמרא", "לובא"] ∧
     (words.drop 9).take 4 = ["צרו", "שדרו", "ליה", "שערי"]) ∧
    (exchange115 = ("זוזי","חמרא","שערי")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 13).take 4 = ["למימר", "דניגרי", "דחמרא", "שערי"]) ∧
    (words[16]? = some exchange115.2.2 ∧ words[15]!.toList.drop 1 = exchange115.2.1.toList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevisRequestAndTheBarleyReply
