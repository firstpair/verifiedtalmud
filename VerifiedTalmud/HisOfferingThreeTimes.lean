import VerifiedTalmud.Catalog
/-! 2a:16–17. To include all partners in a jointly owned offering in placing hands. The first flag is one’s own offering; the second that he is a partner. Rabbi Yehuda does not include partners, so of the three mentions one is spare, from which he derives that an heir does not place hands. The flag marks whether partners are included. -/
namespace Talmud.HisOfferingThreeTimes
open Catalog

def paragraph16 : List String := ["ורבנן", "האי", "קרבנו", "מאי", "עבדי", "ליה", "מיבעי", "ליה", "קרבנו", "ולא", "קרבן", "עובד", "כוכבים", "קרבנו", "ולא", "קרבן", "חבירו", "קרבנו", "לרבות", "כל", "בעלי", "חוברין", "לסמיכה"]
def paragraph17 : List String := ["ורבי", "יהודה", "לרבות", "כל", "בעלי", "חוברין", "לסמיכה", "לית", "ליה", "ואי", "נמי", "אית", "ליה"]

def words : List String := paragraph16 ++ paragraph17
abbrev placesHands (ownOffering jointOwner : Bool) : Bool := ownOffering || jointOwner
abbrev mentions : Nat := 3
abbrev spare (used : Nat) : Nat := mentions - used

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 6 = ["קרבנו", "לרבות", "כל", "בעלי", "חוברין", "לסמיכה"]) ∧
    (placesHands false true = true ∧ placesHands o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 9 = ["ורבי", "יהודה", "לרבות", "כל", "בעלי", "חוברין", "לסמיכה", "לית", "ליה"]) ∧
    ((spare (if b then 3 else 2) = 0) = b ∧ spare 2 = 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HisOfferingThreeTimes
