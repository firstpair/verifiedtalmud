import VerifiedTalmud.Catalog
/-! 11b:15–16. A firstborn owned jointly with others may be shorn. In the baraita no sanctity took hold at all; here some did. The comparison holds only if the two cases agree on this. -/
namespace Talmud.ShearingAConsecratedLimb
open Catalog

def paragraph15 : List String := ["בעי", "מיניה", "מרבא", "הקדיש", "חד", "אבר", "מהו", "בגיזה", "תפשוט", "לך", "מהא", "דתניא", "(דברים", "טו,", "יט)", "לא", "תגוז", "בכור", "צאנך", "אבל", "אתה", "גוזז", "בשלך", "ושל", "אחרים"]
def paragraph16 : List String := ["התם", "לא", "נחתא", "ליה", "קדושה", "כלל", "הכא", "נחתא", "ליה", "קדושה", "לישנא", "אחרינא", "התם", "אין", "בידו", "להקדישו", "הכא", "בידו", "להקדישו"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayShear (firstborn sharedWithOthers : Bool) := !firstborn || sharedWithOthers
abbrev proofHolds (sanctityInSource sanctityInCase : Bool) := sanctityInSource == sanctityInCase

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["מרבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 10 = ["לא", "תגוז", "בכור", "צאנך", "אבל", "אתה", "גוזז", "בשלך", "ושל", "אחרים"]) ∧
    (mayShear true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 10 = ["התם", "לא", "נחתא", "ליה", "קדושה", "כלל", "הכא", "נחתא", "ליה", "קדושה"]) ∧
    (proofHolds false true = false ∧ (proofHolds s c = true ↔ s = c)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.ShearingAConsecratedLimb
