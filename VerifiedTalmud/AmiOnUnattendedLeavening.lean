import VerifiedTalmud.Catalog
/-! 56b:9. Hold placement and subsequent leavening fixed and vary continued presence. Represent Sabbath liability by an open parameter pending the cited objection. Compare only the outcome in this case. -/
namespace Talmud.AmiOnUnattendedLeavening
open Catalog

def words : List String := ["אמר", "ר'", "אמי", "הניח", "שאור", "ע\"ג", "עיסה", "והלך", "וישב", "לו", "ונתחמצה", "מאליה", "חייב", "עליה", "כמעשה", "שבת", "ומעשה", "שבת", "כי", "האי", "גוונא", "מי", "מיחייב", "והאמר", "רבה", "בר", "בר", "חנה"]

abbrev attributed (placed leavened _remained : Bool) := placed && leavened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 2 = ["ר'", "אמי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 24).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 14 = ["אמר", "ר'", "אמי", "הניח", "שאור", "ע\"ג", "עיסה", "והלך", "וישב", "לו", "ונתחמצה", "מאליה", "חייב", "עליה"]) ∧
    (attributed true true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 14).take 14 = ["כמעשה", "שבת", "ומעשה", "שבת", "כי", "האי", "גוונא", "מי", "מיחייב", "והאמר", "רבה", "בר", "בר", "חנה"]) ∧
    (attributed true true false ≠ s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AmiOnUnattendedLeavening
