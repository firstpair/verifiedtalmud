import VerifiedTalmud.Catalog
/-! 110a:10–11. The first flag marks intestinal illness, the second a borrowed robe; mitzva 0 is phylacteries, 1 ritual fringes. Rav Yehuda exempts one with intestinal illness from phylacteries. The flags are as before. His robe was borrowed, and he cites Rav Yehuda for the exemption of a borrowed robe. -/
namespace Talmud.IntestinalIllnessAndTheBorrowedRobe
open Catalog

def paragraph10 : List String := ["חזייה", "דלא", "הוה", "מנח", "תפילין", "אמר", "ליה", "מאי", "טעמא", "לא", "מנחת", "תפילין", "אמר", "ליה", "חולי", "מעיין", "הוא", "ואמר", "רב", "יהודה", "חולי", "מעיין", "פטור", "מן", "התפילין"]
def paragraph11 : List String := ["חזייה", "דלא", "הוה", "קא", "רמי", "חוטי", "אמר", "ליה", "מאי", "טעמא", "לית", "לך", "חוטי", "אמר", "ליה", "טלית", "שאולה", "היא", "ואמר", "רב", "יהודה"]

def words : List String := paragraph10 ++ paragraph11
abbrev exempt (intestinalIll borrowedRobe : Bool) (mitzva : Nat) : Bool := if mitzva = 0 then intestinalIll else borrowedRobe

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 3 = ["ואמר", "רב", "יהודה"]) else
  false

theorem textualCase (i b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 5 = ["חולי", "מעיין", "פטור", "מן", "התפילין"]) ∧
    (exempt i b 0 = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> decide

theorem consequence (i b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 40).take 3 = ["טלית", "שאולה", "היא"]) ∧
    (exempt i b 1 = b) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> decide

end Talmud.IntestinalIllnessAndTheBorrowedRobe
