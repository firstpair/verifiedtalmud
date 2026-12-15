import VerifiedTalmud.Catalog
/-! 80b:12. The flags mark that loaves are needed and that the remedy would bring non-sacred food into the Temple courtyard. Bring loaves on condition: if this is the thanks offering, these are its loaves. The proposer (Lemedin, whom the English identifies as Levi) is left unnamed. Rabbi (Rabbi Yehuda HaNasi) answers that if the loaves are not needed they would be non-sacred food brought into the courtyard, which is not done. -/
namespace Talmud.LoavesBroughtAsNonSacred
open Catalog

def words : List String := ["אמרו", "למדין", "לפני", "רבי", "וליתי", "לחם", "ולימא", "אי", "הך", "דקיימא", "תודה", "היא", "הא", "לחמה", "אי", "לא", "ליפוק", "לחולין", "אמר", "להו", "וכי", "מכניסין", "חולין", "לעזרה"]

abbrev viable (needsLoaves chullinIntoCourtyard : Bool) : Bool := needsLoaves && !chullinIntoCourtyard

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 10 = ["וליתי", "לחם", "ולימא", "אי", "הך", "דקיימא", "תודה", "היא", "הא", "לחמה"]) ∧
    (viable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 4 = ["וכי", "מכניסין", "חולין", "לעזרה"]) ∧
    (viable n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.LoavesBroughtAsNonSacred
