import VerifiedTalmud.Catalog
/-! 89b:15–16. A true flag means the first man divorces and the second marries her. A false flag is the reverse order. The second ruling is attributed here to Rav Shinnana son of Rav Idi, taken as the sage elsewhere called Rav Sheisha son of Rav Idi. -/
namespace Talmud.WhichBetrothalDissolved
open Catalog

def paragraph15 : List String := ["א\"ר", "הונא", "מגרש", "ראשון", "ונושא", "שני", "אבל", "מגרש", "שני", "ונושא", "ראשון", "לא", "מאי", "טעמא", "אתי", "למימר", "מחזיר", "גרושתו", "מן", "האירוסין"]
def paragraph16 : List String := ["רב", "שיננא", "בריה", "דרב", "אידי", "אמר", "אף", "מגרש", "שני", "ונושא", "ראשון", "מימר", "אמרי", "עייני", "רבנן", "בקידושי", "וקידושי", "טעות", "הוה"]

def words : List String := paragraph15 ++ paragraph16
abbrev huna (divorcesFirst : Bool) := divorcesFirst
abbrev idiSon (_divorcesFirst : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 1 = ["הונא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 21).take 4 = ["שיננא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 2).take 10 = ["מגרש", "ראשון", "ונושא", "שני", "אבל", "מגרש", "שני", "ונושא", "ראשון", "לא"]) ∧
    (huna f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 26).take 5 = ["אף", "מגרש", "שני", "ונושא", "ראשון"]) ∧
    (huna f ≠ idiSon f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhichBetrothalDissolved
