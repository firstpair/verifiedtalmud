import VerifiedTalmud.Catalog
/-! 19a:1. The first flag marks Rabbi Yehuda’s view, the second that most such pieces are of the four impure kinds of blood. He follows the majority of pieces, so she is impure exactly when the majority is. The Rabbis do not follow the majority of pieces, so on their view the majority does not make her impure. -/
namespace Talmud.FollowTheMajorityOfPieces
open Catalog

def words : List String := ["ואינה", "יודעת", "מה", "הפילה", "רבי", "יהודה", "סבר", "זיל", "בתר", "רוב", "חתיכות", "ורוב", "חתיכות", "של", "ארבע", "מיני", "דמים", "הויין", "ורבנן", "סברי", "זיל", "בתר", "רוב", "חתיכות", "לא", "אמרינן"]

abbrev impureByMajority (yehudaView majorityBlood : Bool) : Bool := yehudaView && majorityBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 7 = ["רבי", "יהודה", "סבר", "זיל", "בתר", "רוב", "חתיכות"]) ∧
    (impureByMajority true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 6 = ["זיל", "בתר", "רוב", "חתיכות", "לא", "אמרינן"]) ∧
    (impureByMajority false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FollowTheMajorityOfPieces
