import VerifiedTalmud.Catalog
/-! 28a:10–11. Consider three candidates ranked by an integer quality score. With scores in increasing order allowing ties, the reading of one as uniquely distinguished requires only a strict gap at the top. Among three candidates a tied pair prevents a unique maximum only if its score reaches or exceeds that of the third. A lower tie leaves a single best choice. This is one model of distinction within the flock. -/
namespace Talmud.AkivaAndTheChoiceOfOneLamb
open Catalog

def paragraph10 : List String := ["שאל", "ר\"ע", "את", "רבי", "נחוניא", "הגדול", "(אמר", "לו)", "במה", "הארכת", "ימים", "אתו", "גווזי", "וקא", "מחו", "ליה", "סליק", "יתיב", "ארישא", "דדיקלא", "א\"ל", "רבי", "אם", "נאמר", "(במדבר", "כח,", "ד)", "כבש", "למה", "נאמר", "אחד", "אמר", "להו", "צורבא", "מדרבנן", "הוא", "שבקוהו"]
def paragraph11 : List String := ["א\"ל", "אחד", "מיוחד", "שבעדרו"]

def words : List String := paragraph10 ++ paragraph11
def uniqueBest (x y z : Nat) := (y < x ∧ z < x) ∨ (x < y ∧ z < y) ∨ (x < z ∧ y < z)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (x y z : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 4 = ["כבש", "למה", "נאמר", "אחד"] ∧
     (words.drop 38).take 3 = ["אחד", "מיוחד", "שבעדרו"]) ∧
    (x ≤ y → y ≤ z → (uniqueBest x y z ↔ y < z)) := by
  refine ⟨by decide, ?_⟩
  unfold uniqueBest
  omega

theorem consequence (x z : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 28).take 3 = ["למה", "נאמר", "אחד"] ∧
     (words.drop 39).take 2 = ["מיוחד", "שבעדרו"]) ∧
    (¬ uniqueBest x x z ↔ z ≤ x) := by
  refine ⟨by decide, ?_⟩
  unfold uniqueBest
  omega

end Talmud.AkivaAndTheChoiceOfOneLamb
