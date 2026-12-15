import VerifiedTalmud.Catalog
/-! 10b:5–6. The first flag marks a service done by hand, the second one done with a vessel. Like the sin offering, a service done by hand is done with the right hand. Rabbi Yehuda son of Rabbi Ḥiyya is the catalog’s Yehudah b. Hiyya; Rabbi Shimon, whose view he explains, is taken to be the Tanna Rabbi Shimon bar Yoḥai. The flags are as before. Like the guilt offering, a service done with a vessel may be done with the left hand. -/
namespace Talmud.RightHandLikeTheSinOffering
open Catalog

def paragraph5 : List String := ["אי", "לקמיצה", "גופה", "אליבא", "דר'", "שמעון", "מדר'", "יהודה", "בריה", "דר'", "חייא", "נפקא", "דאמר", "ר'", "יהודה", "בריה", "דר'", "חייא", "מאי", "טעמא", "דר\"ש", "דאמר", "קרא", "(ויקרא", "ו,", "י)", "קדש", "קדשים", "היא", "כחטאת", "וכאשם"]
def paragraph6 : List String := ["בא", "לעובדה", "ביד", "עובדה", "בימין", "כחטאת", "בא", "לעובדה", "בכלי", "עובדה", "בשמאל", "כאשם"]

def words : List String := paragraph5 ++ paragraph6
abbrev rightHandRequired (byHand withVessel : Bool) : Bool := byHand && !withVessel

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 7).take 2 = ["יהודה", "בריה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["דר'", "שמעון"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 6 = ["בא", "לעובדה", "ביד", "עובדה", "בימין", "כחטאת"]) ∧
    (rightHandRequired true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (h : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 6 = ["בא", "לעובדה", "בכלי", "עובדה", "בשמאל", "כאשם"]) ∧
    (rightHandRequired h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RightHandLikeTheSinOffering
