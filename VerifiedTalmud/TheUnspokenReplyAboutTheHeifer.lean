import VerifiedTalmud.Catalog
/-! 25a:6. The opening records silence and only after departure introduces the retrospective question. Acceptance of the alternative rules out rejecting it solely for lack of the particular rite. This models the proposed reply alone. -/
namespace Talmud.TheUnspokenReplyAboutTheHeifer
open Catalog

def words : List String := ["אישתיק", "לבתר", "דנפק", "אמר", "מאי", "טעמא", "לא", "אמינא", "ליה", "דר\"ש", "סבר", "עגלה", "בשחיטה", "כשירה"]

abbrev unavailable (requiresSpecificRite alternateAccepted : Bool) := requiresSpecificRite && !alternateAccepted

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 1 = ["דר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["אישתיק", "לבתר", "דנפק", "אמר"] ∧
     (words.drop 4).take 5 = ["מאי", "טעמא", "לא", "אמינא", "ליה"]) ∧
    (words.take 4 = ["אישתיק","לבתר","דנפק","אמר"] ∧ words[4]? = some "מאי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 3 = ["עגלה", "בשחיטה", "כשירה"]) ∧
    (unavailable r true = false ∧ unavailable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheUnspokenReplyAboutTheHeifer
