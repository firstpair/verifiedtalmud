import VerifiedTalmud.Catalog
/-! 86b:5–6. Rav Pappa: he humiliated him on the riverbank, where the bather is still subject to shame; the flags mark a bathhouse and the riverbank. Rabbi Abba bar Memel’s, which Rav Zevid explains; anyone the model marks as raising it is Rabbi Abba bar Memel, taken as the catalog’s Rebbi Abba bar Mamal. -/
namespace Talmud.HumiliatedOnTheRiverBank
open Catalog

def paragraph5 : List String := ["ביישו", "בבית", "המרחץ", "חייב", "בית", "המרחץ", "בר", "בושת", "הוא", "אמר", "רב", "פפא", "שביישו", "על", "גב", "הנהר"]
def paragraph6 : List String := ["בעי", "ר'", "אבא", "בר", "ממל", "ביישו", "ישן", "ומת", "מהו", "מאי", "קמבעיא", "ליה", "אמר", "רב", "זביד", "הכי", "קמבעיא", "ליה", "משום", "כיסופא", "הוא", "והא", "מית", "ליה", "ולית", "ליה", "כיסופא", "או", "דלמא", "משום", "זילותא", "הוא", "והא", "אוזליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev liable (bathhouse riverBank : Bool) : Bool := !bathhouse || riverBank
abbrev dilemmaOf (p : Person) : Bool := decide (p = «rebbi-abba-b-rebbi-mamal»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 9).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 18).take 3 = ["אבא", "בר", "ממל"]) else
  if p = «rav-zevid» then decide ((words.drop 28).take 3 = ["אמר", "רב", "זביד"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 12).take 4 = ["שביישו", "על", "גב", "הנהר"]) ∧
    (liable true true = true ∧ liable true false = false ∧ liable false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 16).take 5 = ["בעי", "ר'", "אבא", "בר", "ממל"]) ∧
    (∀ p : Person, dilemmaOf p = true → p = «rebbi-abba-b-rebbi-mamal») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.HumiliatedOnTheRiverBank
