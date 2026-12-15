import VerifiedTalmud.Catalog
/-! 120b:16–17. Under Eliezer the liquid of other kinds can also retain the status of the produce. Yehoshua retains the local categories of wine and oil. -/
namespace Talmud.LiquidsOfTerumaAndFirstFruits
open Catalog

def paragraph16 : List String := ["דר'", "אליעזר", "סבר", "דון", "מינה", "ומינה", "מה", "בכורים", "משקין", "היוצא", "מהן", "כמותן", "אף", "תרומה", "נמי", "משקין", "היוצא", "מהן", "כמותן", "ומינה", "מה", "בכורים", "אפי'", "שאר", "מינין", "אף", "תרומה", "נמי", "אפילו", "שאר", "מינין"]
def paragraph17 : List String := ["ורבי", "יהושע", "סבר", "דון", "מינה", "מה", "בכורים", "משקין", "היוצאין", "מהן", "כמותן", "אף", "תרומה", "משקין", "היוצאין", "מהן", "כמותן", "ואוקי", "באתרה", "מה", "משקין", "דקדשים", "בתרומה", "תירוש", "ויצהר", "אין", "מידי", "אחרינא", "לא", "אף", "משקין", "היוצאין", "מהן", "כמותן", "תירוש", "ויצהר", "אין", "מידי", "אחרינא", "לא"]

def words : List String := paragraph16 ++ paragraph17
abbrev followsProduce (eliezer wine oil : Bool) := eliezer || wine || oil

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["דר'", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 31).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (w o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 6 = ["דר'", "אליעזר", "סבר", "דון", "מינה", "ומינה"] ∧
     (words.drop 25).take 6 = ["אף", "תרומה", "נמי", "אפילו", "שאר", "מינין"]) ∧
    (followsProduce true w o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem consequence (w o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 31).take 5 = ["ורבי", "יהושע", "סבר", "דון", "מינה"] ∧
     (words.drop 48).take 2 = ["ואוקי", "באתרה"] ∧
     (words.drop 54).take 6 = ["תירוש", "ויצהר", "אין", "מידי", "אחרינא", "לא"]) ∧
    (followsProduce true w o ≠ followsProduce false w o ↔ w = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

end Talmud.LiquidsOfTerumaAndFirstFruits
