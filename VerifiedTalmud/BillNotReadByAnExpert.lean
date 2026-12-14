import VerifiedTalmud.Catalog
/-! 91b:9–10. The first flag marks a defect in the bill, the second that she could have had it read by an expert. The answer to "what could she have done?" is that she should have had it read, so the defect is held against her. A folded bill needs a witness for each fold; a bald bill has fewer witnesses than folds. The counts three and two are illustrative. -/
namespace Talmud.BillNotReadByAnExpert
open Catalog

def paragraph9 : List String := ["אמר", "רב", "אשי", "תא", "שמע", "שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה", "ואמאי", "נימא", "מאי", "הוה", "לה", "למיעבד", "איבעי", "לה", "לאקרויי", "לגיטא"]
def paragraph10 : List String := ["אמר", "רבינא", "תא", "שמע", "כנסה", "בגט", "קרח", "תצא", "מזה", "ומזה", "כו'", "איבעי", "לה", "לאקרויי", "לגיטא"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustLeave (defect couldHaveChecked : Bool) : Bool := defect && couldHaveChecked
abbrev foldedValid (folds witnesses : Nat) : Bool := decide (folds ≤ witnesses)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "רב", "אשי", "תא"]) else
  if p = «ravina-(i)» then decide ((words.drop 29).take 3 = ["אמר", "רבינא", "תא"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 7 = ["שינה", "שמו", "ושמה", "שם", "עירו", "ושם", "עירה"]) ∧
    (mustLeave true true = true ∧ (mustLeave d c = true → d = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 33).take 3 = ["כנסה", "בגט", "קרח"]) ∧
    (foldedValid 3 2 = false ∧ foldedValid 3 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BillNotReadByAnExpert
