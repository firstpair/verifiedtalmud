import VerifiedTalmud.Catalog
/-! 70a:15–16. Yes; the Sages do not penalize him for not joining. The first flag marks a single receiver, the second that the receivers joined. Yes; for Rabbah this clause reveals the first, for Abaye it rules out a decree. The flags are as before. -/
namespace Talmud.TwoWhoJoinedGrantToOne
open Catalog

def paragraph15 : List String := ["ושנים", "שעירבו", "נותנין", "רשותן", "לאחד", "שלא", "עירב", "פשיטא", "מהו", "דתימא", "כיון", "דלא", "עירב", "ליקנסיה", "קמ\"ל"]
def paragraph16 : List String := ["וב'", "שלא", "עירבו", "נותנין", "רשותן", "לשנים", "שעירבו", "לרבה", "תנא", "סיפא", "לגלויי", "רישא", "לאביי", "ב'", "שלא", "עירבו", "איצטריכא", "ליה", "סד\"א", "לגזר", "דלמא", "אתי", "לבטולי", "להו", "קמ\"ל"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayGrant (receiverAlone receiverJoined : Bool) := receiverAlone || receiverJoined

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 3 = ["לרבה", "תנא", "סיפא"]) else
  if p = «abaye» then decide ((words.drop 27).take 1 = ["לאביי"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["ושנים", "שעירבו", "נותנין", "רשותן", "לאחד", "שלא", "עירב"]) ∧
    (mayGrant true j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 6 = ["שלא", "עירבו", "נותנין", "רשותן", "לשנים", "שעירבו"]) ∧
    (mayGrant a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoWhoJoinedGrantToOne
