import VerifiedTalmud.Catalog
/-! 30a:4–5. The second flag marks cooking the same kind of food. Rav requires breaking them. He allows keeping the pots and using them for either kind. -/
namespace Talmud.PotsAfterPesach
open Catalog

def paragraph4 : List String := ["אמר", "רב", "קדירות", "בפסח", "ישברו", "ואמאי", "לשהינהו", "אחר", "הפסח", "וליעבד", "בהו", "שלא", "במינן", "גזירה", "דילמא", "אתו", "למיעבד", "בהו", "במינו"]
def paragraph5 : List String := ["ושמואל", "אמר", "לא", "ישברו", "אבל", "משהי", "להו", "לאחר", "זמנו", "ועביד", "בהו", "בין", "במינו", "בין", "שלא", "במינו"]

def words : List String := paragraph4 ++ paragraph5
abbrev usableAfterward (followShmuel sameKind : Bool) := followShmuel

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "קדירות"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "קדירות", "בפסח", "ישברו"]) ∧
    (usableAfterward false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 5 = ["בין", "במינו", "בין", "שלא", "במינו"]) ∧
    (usableAfterward true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PotsAfterPesach
