import VerifiedTalmud.Catalog
/-! 29b:8–9. The flag says whether it is sold in the Jubilee Year itself; the number is crop years. A sale adjacent to the Jubilee or far from it stands for the two years of crops; not in the Jubilee Year itself. First flag: the sale took place in the Jubilee Year; second: Rav’s reading. It is sold in principle and leaves at once, not for the years of crops. -/
namespace Talmud.FieldSoldInTheJubileeYear
open Catalog

def paragraph8 : List String := ["מיתיבי", "אחר", "היובל", "שנים", "תקנה", "מלמד", "שמוכרין", "סמוך", "ליובל", "מופלג", "מן", "היובל", "מנין", "ת\"ל", "(ויקרא", "כה,", "טז)", "לפי", "רוב", "השנים", "ולפי", "מעוט", "השנים"]
def paragraph9 : List String := ["ובשנת", "היובל", "עצמה", "לא", "ימכור", "ואם", "מכר", "אינה", "מכורה", "אמר", "לך", "רב", "אינה", "מכורה", "למספר", "שני", "תבואות", "אבל", "מכורה", "היא", "ויוצאה"]

def words : List String := paragraph8 ++ paragraph9
abbrev staysTwoYears (soldInJubilee : Bool) (years : Nat) : Bool := !soldInJubilee && decide (2 ≤ years)
abbrev soldAndLeaves (inJubileeYear ravView : Bool) : Bool := inJubileeYear && ravView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 34).take 1 = ["רב"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["מלמד", "שמוכרין", "סמוך", "ליובל"]) ∧
    (staysTwoYears false 2 = true ∧ staysTwoYears true 2 = false ∧ staysTwoYears j 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 40).take 4 = ["אבל", "מכורה", "היא", "ויוצאה"]) ∧
    (soldAndLeaves true true = true ∧ soldAndLeaves false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FieldSoldInTheJubileeYear
