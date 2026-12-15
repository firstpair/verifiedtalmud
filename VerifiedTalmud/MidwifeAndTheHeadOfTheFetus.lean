import VerifiedTalmud.Catalog
/-! 72a:4–5. The first flag marks the mother herself, the second that the fetus was touched. Rav Hoshaya explains a rabbinic decree: the fetus might have put its head out unnoticed, so the midwife who touches it is impure. The flags are as before. A woman senses her own body and would know whether the head came out, so the decree does not apply to her. -/
namespace Talmud.MidwifeAndTheHeadOfTheFetus
open Catalog

def paragraph4 : List String := ["מאי", "טעמא", "אמר", "רב", "הושעיא", "גזירה", "שמא", "יוציא", "ולד", "ראשו", "חוץ", "לפרוזדור"]
def paragraph5 : List String := ["אי", "הכי", "אשה", "נמי", "אשה", "מרגשת", "בעצמה", "ותימא", "לה", "לחיה", "טרידא"]

def words : List String := paragraph4 ++ paragraph5
abbrev impureByDecree (isMother touched : Bool) : Bool := touched && !isMother

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 2).take 3 = ["אמר", "רב", "הושעיא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 5).take 5 = ["גזירה", "שמא", "יוציא", "ולד", "ראשו"]) ∧
    (impureByDecree false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 16).take 3 = ["אשה", "מרגשת", "בעצמה"]) ∧
    (impureByDecree true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MidwifeAndTheHeadOfTheFetus
