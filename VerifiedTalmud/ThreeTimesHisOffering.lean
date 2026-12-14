import VerifiedTalmud.Catalog
/-! 2a:8–10. The term is written three times, and each exclusion uses one. He draws the gentile and the fellow from one verse, which leaves one of the three for joint owners. -/
namespace Talmud.ThreeTimesHisOffering
open Catalog

def paragraph8 : List String := ["וסמיכה", "גופה", "מנלן", "תלת", "(ויקרא", "ג,", "א)", "קרבנו", "כתיבי", "חד", "קרבנו", "ולא", "קרבן", "עובד", "כוכבים", "וחד", "קרבנו", "ולא", "קרבן", "חבירו", "וחד", "קרבנו", "ולא", "קרבן", "אביו"]
def paragraph9 : List String := ["ולר'", "מאיר", "דאמר", "יורש", "סומך", "והכתיב", "קרבנו", "ההוא", "מיבעי", "ליה", "לרבות", "כל", "בעלי", "חוברין", "לסמיכה"]
def paragraph10 : List String := ["ורבי", "יהודה", "בעלי", "חוברין", "לסמיכה", "לית", "ליה", "מאי", "טעמא", "דהא", "לא", "מיחד", "קרבן", "דידהו", "ואיבעית", "אימא", "לעולם", "אית", "ליה", "וקרבן", "עובד", "כוכבים", "וקרבן", "חבירו", "מחד", "קרא", "נפקא", "דאייתר", "ליה", "חד", "לבעלי", "חוברין", "לסמיכה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def versesUsed (gentileAndFellowTogether : Bool) : Nat := if gentileAndFellowTogether then 2 else 3
def spare (written : Nat) (gentileAndFellowTogether : Bool) : Nat := written - versesUsed gentileAndFellowTogether

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 4 = ["מאיר", "דאמר", "יורש", "סומך"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 3 = ["ורבי", "יהודה", "בעלי"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["וסמיכה", "גופה", "מנלן", "תלת"]) ∧
    (w = 3 → spare w false = 0) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (w : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 64).take 9 = ["מחד", "קרא", "נפקא", "דאייתר", "ליה", "חד", "לבעלי", "חוברין", "לסמיכה"]) ∧
    (w = 3 → spare w true = 1) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.ThreeTimesHisOffering
