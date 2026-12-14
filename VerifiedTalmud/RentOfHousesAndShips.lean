import VerifiedTalmud.Catalog
/-! 55a:6–7. The flags record that the property wears out and that the wear is noticeable. Rava leaves open whether unnoticed wear keeps the rent within produce, and the model takes that side. The flags record that he came in person and that he mixed the cup himself. The story reports both. -/
namespace Talmud.RentOfHousesAndShips
open Catalog

def paragraph6 : List String := ["אהדרוהו", "לקמיה", "דרבא", "אמר", "הא", "לא", "קא", "מיבעיא", "לי", "דעללתא", "כל", "מילי", "משמע", "הדא", "הוא", "דאיבעיא", "לי", "שכר", "בתים", "ושכר", "ספינות", "מאי", "מי", "אמרינן", "כיון", "דפחתן", "לאו", "עללתא", "היא", "או", "דילמא", "כיון", "דלא", "ידיע", "פחתייהו", "עללתא", "היא", "אמרוה", "רבנן", "קמיה", "דרב", "יוסף", "אמר", "וכי", "מאחר", "דלא", "צריך", "לן", "אמאי", "שלח", "לן", "איקפד", "רב", "יוסף"]
def paragraph7 : List String := ["שמע", "רבא", "ואתא", "לקמיה", "במעלי", "יומא", "דכפורי", "אשכחיה", "לשמעיה", "דהוה", "קא", "מזיג", "קמיה", "כסא", "דחמרא", "אמר", "ליה", "הב", "לי", "דאמזיג", "ליה", "אנא", "יהב", "ליה", "וקא", "מזיג", "איהו", "כסא", "דחמרא", "כי", "קא", "שתי", "אמר", "הדין", "מיזגא", "דמי", "למיזגא", "דרבא", "בריה", "דרב", "יוסף", "בר", "חמא", "אמר", "ליה", "הוא", "ניהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev produce (wears wearSeen : Bool) := !(wears && wearSeen)
abbrev reconciled (came served : Bool) := came && served

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["לקמיה", "דרבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 39).take 3 = ["קמיה", "דרב", "יוסף"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 5 = ["שכר", "בתים", "ושכר", "ספינות", "מאי"]) ∧
    (produce w s = false ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (c s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 87).take 10 = ["הדין", "מיזגא", "דמי", "למיזגא", "דרבא", "בריה", "דרב", "יוסף", "בר", "חמא"]) ∧
    (reconciled c s = true ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.RentOfHousesAndShips
