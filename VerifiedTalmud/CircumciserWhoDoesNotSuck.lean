import VerifiedTalmud.Catalog
/-! 133b:14–15. The first flag says he does not suck, the second that this endangers the child. Such a circumciser is a danger and is removed. The first flag says the blood is still attached to the wound rather than pooled apart, the second that it is Shabbat. Because the blood is attached, leaving it is a danger, so suction is permitted even on Shabbat; were it pooled apart, Shabbat would not be set aside for it. -/
namespace Talmud.CircumciserWhoDoesNotSuck
open Catalog

def paragraph14 : List String := ["מוצצין", "וכו':", "אמר", "רב", "פפא", "האי", "אומנא", "דלא", "מייץ", "סכנה", "הוא", "ועברינן", "ליה"]
def paragraph15 : List String := ["פשיטא", "מדקא", "מחללי", "עליה", "שבתא", "סכנה", "הוא", "מהו", "דתימא", "האי", "דם", "מיפקד", "פקיד", "קמ\"ל", "חבורי", "מיחבר"]

def words : List String := paragraph14 ++ paragraph15
abbrev removeCircumciser (doesNotSuck endangers : Bool) := doesNotSuck && endangers
abbrev suctionPermitted (bloodAttached onShabbat : Bool) := bloodAttached || !onShabbat

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 5 = ["אמר", "רב", "פפא", "האי", "אומנא"]) else
  false

theorem textualCase (n e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 8 = ["האי", "אומנא", "דלא", "מייץ", "סכנה", "הוא", "ועברינן", "ליה"]) ∧
    (removeCircumciser n e = true ↔ n = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 27).take 2 = ["חבורי", "מיחבר"]) ∧
    (suctionPermitted a s = false ↔ a = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.CircumciserWhoDoesNotSuck
