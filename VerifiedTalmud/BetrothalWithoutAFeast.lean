import VerifiedTalmud.Catalog
/-! 43b:10–11. First flag: the act is marriage (not betrothal); second: a feast is held. Perhaps only the betrothal feast is forbidden, not the betrothal itself. First flag: marriage; second: a feast. Marriage without a feast is still joy; betrothal without a feast is not. -/
namespace Talmud.BetrothalWithoutAFeast
open Catalog

def paragraph10 : List String := ["מתקיף", "לה", "רב", "אשי", "ממאי", "דליארס", "ליארס", "ממש", "דלמא", "למיעבד", "סעודת", "אירוסין", "הוא", "דאסור", "הא", "ליארס", "שפיר", "דמי"]
def paragraph11 : List String := ["אי", "הכי", "מלישא", "לינשא", "נמי", "למיעבד", "סעודת", "נשואין", "הוא", "דאסור", "הא", "לישא", "שפיר", "דמי", "הכי", "השתא", "בשלמא", "נשואין", "בלא", "סעודה", "איכא", "שמחה", "אלא", "אירוסין", "בלא", "סעודה", "מי", "איכא", "שמחה"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbiddenInAv (marriage feast : Bool) : Bool := marriage || feast
abbrev joy (marriage feast : Bool) : Bool := marriage || feast

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 10 = ["דלמא", "למיעבד", "סעודת", "אירוסין", "הוא", "דאסור", "הא", "ליארס", "שפיר", "דמי"]) ∧
    (forbiddenInAv false true = true ∧ forbiddenInAv false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 34).take 13 = ["בשלמא", "נשואין", "בלא", "סעודה", "איכא", "שמחה", "אלא", "אירוסין", "בלא", "סעודה", "מי", "איכא", "שמחה"]) ∧
    (joy true false = true ∧ joy false false = false ∧ joy m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BetrothalWithoutAFeast
