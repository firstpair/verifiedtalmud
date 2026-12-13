import VerifiedTalmud.Catalog
/-! 68b:6–9. Model two independent issues in the replies of Rav and Shmuel. If the courtyard is fully relinquished, observing whether the house too was relinquished identifies the scope of the act. Otherwise the two scopes give the same observed pair. Failure to relinquish the house alone cannot determine whether withdrawal from the courtyard was complete. But in a case covering both, the two outcomes necessarily agree. -/
namespace Talmud.RavAndShmuelOnScopeAndWithdrawal
open Catalog

def paragraph6 : List String := ["לימא", "רב", "ושמואל", "בפלוגתא", "דרבנן", "ור'", "אליעזר", "קא", "מיפלגי"]
def paragraph7 : List String := ["דרב", "דאמר", "כרבנן", "ושמואל", "דאמר", "כר\"א"]
def paragraph8 : List String := ["אמר", "לך", "רב", "אנא", "דאמרי", "אפי'", "לרבי", "אליעזר", "עד", "כאן", "לא", "קאמר", "רבי", "אליעזר", "התם", "המבטל", "רשות", "חצירו", "רשות", "ביתו", "ביטל", "משום", "דבבית", "בלא", "חצר", "לא", "דיירי", "אינשי", "אבל", "לענין", "איסתלוקי", "מי", "אמר"]
def paragraph9 : List String := ["ושמואל", "אמר", "אנא", "דאמרי", "אפילו", "כרבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "התם", "אלא", "מאי", "דבטיל", "בטיל", "ודלא", "בטיל", "לא", "בטיל", "אבל", "מאי", "דבטיל", "מיהא", "איסתלק", "לגמרי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def effective (includesHouse complete : Bool) := (complete, includesHouse && complete)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["ושמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 6 = ["המבטל", "רשות", "חצירו", "רשות", "ביתו", "ביטל"] ∧
     (words.drop 69).take 5 = ["מאי", "דבטיל", "מיהא", "איסתלק", "לגמרי"]) ∧
    (effective a c = effective b c ↔ c = false ∨ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 43).take 5 = ["אבל", "לענין", "איסתלוקי", "מי", "אמר"] ∧
     (words.drop 61).take 7 = ["מאי", "דבטיל", "בטיל", "ודלא", "בטיל", "לא", "בטיל"]) ∧
    ((effective false c).2 = (effective true false).2 ∧ (effective true c).1 = (effective true c).2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RavAndShmuelOnScopeAndWithdrawal
