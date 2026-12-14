import VerifiedTalmud.Catalog
/-! 23a:6–7. If he has no children, because of procreation, or if his wife left him young children, for their care; the first flag marks children, the second young children. Thirty days; the definition marks a day count of at least thirty. -/
namespace Talmud.YosefTheKohenAndHisWifesSister
open Catalog

def paragraph6 : List String := ["ואם", "אין", "לו", "בנים", "מותר", "לישא", "לאלתר", "משום", "ביטול", "פריה", "ורביה", "הניחה", "לו", "בנים", "קטנים", "מותר", "לישא", "לאלתר", "מפני", "פרנסתן"]
def paragraph7 : List String := ["מעשה", "שמתה", "אשתו", "של", "יוסף", "הכהן", "ואמר", "לאחותה", "בבית", "הקברות", "לכי", "ופרנסי", "את", "בני", "אחותך", "ואעפ\"כ", "לא", "בא", "עליה", "אלא", "לזמן", "מרובה", "מאי", "לזמן", "מרובה", "אמר", "רב", "פפא", "לאחר", "שלשים", "יום"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayMarryNow (hasChildren youngChildren : Bool) := !hasChildren || youngChildren
abbrev relationsAllowed (days : Nat) : Bool := decide (30 ≤ days)

def inPassage (p : Person) : Bool :=
  if p = «joseph-the-priest» then decide ((words.drop 24).take 3 = ["יוסף", "הכהן", "ואמר"]) else
  if p = «rav-pappa» then decide ((words.drop 46).take 3 = ["רב", "פפא", "לאחר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «joseph-the-priest» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 7 = ["ואם", "אין", "לו", "בנים", "מותר", "לישא", "לאלתר"]) ∧
    (mayMarryNow false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «joseph-the-priest» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 46).take 5 = ["רב", "פפא", "לאחר", "שלשים", "יום"]) ∧
    (relationsAllowed 30 = true ∧ relationsAllowed 29 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefTheKohenAndHisWifesSister
