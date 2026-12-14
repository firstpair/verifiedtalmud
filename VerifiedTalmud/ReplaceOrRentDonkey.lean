import VerifiedTalmud.Catalog
/-! 79a:7–8. A true flag means the hire named this particular donkey. The flags record whether the carcass value suffices to buy or to rent an animal. The opposing view, which permits renting, is not named in these paragraphs. -/
namespace Talmud.ReplaceOrRentDonkey
open Catalog

def paragraph7 : List String := ["היכי", "דמי", "אי", "דא\"ל", "חמור", "סתם", "הא", "חייב", "להעמיד", "לו", "חמור", "אחר", "אי", "דא\"ל", "חמור", "זה", "אם", "יש", "בדמיה", "ליקח", "יקח"]
def paragraph8 : List String := ["לא", "צריכא", "בשאין", "בדמיה", "ליקח", "אם", "יש", "בדמיה", "לשכור", "ישכור", "רב", "לטעמיה", "דאמר", "רב", "לא", "מכלינן", "קרנא"]

def words : List String := paragraph7 ++ paragraph8
abbrev mustReplace (specific : Bool) := !specific
abbrev ravAllows (canBuy : Bool) := canBuy
abbrev otherAllows (canBuy canRent : Bool) := canBuy || canRent

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 31).take 2 = ["רב", "לטעמיה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 6 = ["הא", "חייב", "להעמיד", "לו", "חמור", "אחר"]) ∧
    (mustReplace s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 21).take 9 = ["לא", "צריכא", "בשאין", "בדמיה", "ליקח", "אם", "יש", "בדמיה", "לשכור"] ∧
     (words.drop 31).take 7 = ["רב", "לטעמיה", "דאמר", "רב", "לא", "מכלינן", "קרנא"]) ∧
    (ravAllows b ≠ otherAllows b r ↔ b = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.ReplaceOrRentDonkey
