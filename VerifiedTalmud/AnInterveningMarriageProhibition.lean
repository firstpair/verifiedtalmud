import VerifiedTalmud.Catalog
/-! 4a:10–12. Rav Giddel reports Rav’s explanation of Rabbi Yehuda. Test consecutive verses against the Rabbis’ stricter adjacency of clauses. The father’s wife clause intervenes before the garment clause. Count only the two prohibitions under discussion for the woman awaiting levirate marriage. Hold the first in place and vary application of the garment clause. -/
namespace Talmud.AnInterveningMarriageProhibition
open Catalog

def paragraph10 : List String := ["וממאי", "דבאנוסה", "כתיב", "מעילויה", "דקרא", "דכתיב", "(דברים", "כב,", "כט)", "ונתן", "האיש", "השוכב", "עמה", "לאבי", "הנערה", "חמשים", "כסף", "וסמיך", "ליה", "לא", "יקח", "איש", "וגו'"]
def paragraph11 : List String := ["ורבנן", "אי", "הוה", "סמיך", "ליה", "כדקאמרת", "השתא", "דלא", "סמיך", "ליה", "(דכתיב", "לא", "יקח", "איש", "את", "אשת", "אביו", "בנתים)"]
def paragraph12 : List String := ["בשומרת", "יבם", "הכתוב", "מדבר", "ולעבור", "עליו", "בשני", "לאוין"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
def context4ap9 : List String := ["ואמר", "רב", "גידל", "אמר", "רב", "מ\"ט", "דרבי", "יהודה", "דכתיב", "(דברים", "כג,", "א)", "לא", "יקח", "איש", "את", "אשת", "אביו", "ולא", "יגלה", "כנף", "אביו", "כנף", "שראה", "אביו", "לא", "יגלה"]
def joined (clause intervenes : Bool) := !clause || !intervenes
def count (waiting additional : Bool) : Nat :=
  if waiting then if additional then 2 else 1 else 0
def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((context4ap9.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((context4ap9.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context4ap9.drop 6).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (intervenes : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 2 = ["מעילויה", "דקרא"] ∧
     (words.drop 13).take 10 = ["לאבי", "הנערה", "חמשים", "כסף", "וסמיך", "ליה", "לא", "יקח", "איש", "וגו'"] ∧
     (words.drop 29).take 4 = ["השתא", "דלא", "סמיך", "ליה"]) ∧
    (((context4ap9.drop 12).take 10 = ["לא", "יקח", "איש", "את", "אשת", "אביו", "ולא", "יגלה", "כנף", "אביו"]) ∧ (joined false intervenes ≠ joined true intervenes ↔ intervenes = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases intervenes <;> decide

theorem consequence (waiting : Bool) :
    ((words.drop 34).take 7 = ["לא", "יקח", "איש", "את", "אשת", "אביו", "בנתים)"] ∧
     (words.drop 41).take 8 = ["בשומרת", "יבם", "הכתוב", "מדבר", "ולעבור", "עליו", "בשני", "לאוין"]) ∧
    (count waiting true = count waiting false + 1 ↔ waiting = true) := by
  refine ⟨by decide, ?_⟩
  cases waiting <;> decide

end Talmud.AnInterveningMarriageProhibition
