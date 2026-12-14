import VerifiedTalmud.Catalog
/-! 44a:14–15. The first flag marks one who owns both, the second Rav Ḥisda’s first view, under which lacking one prevents wearing the other. One who cannot fulfill two mitzvot should still fulfill the one he can: wearing one pair counts as one mitzva, both as two. -/
namespace Talmud.HandPhylacteriesWithoutTheHead
open Catalog

def paragraph14 : List String := ["תפלה", "של", "יד", "אינה", "מעכבת:", "אמר", "רב", "חסדא", "לא", "שנו", "אלא", "שיש", "לו", "אבל", "אין", "לו", "מעכבת"]
def paragraph15 : List String := ["אמרו", "לו", "אמרת", "אמר", "להו", "לא", "אלא", "מאן", "דלית", "ליה", "תרי", "מצות", "חד", "מצוה", "נמי", "לא", "ליעביד", "ומעיקרא", "מאי", "סבר", "גזירה", "שמא", "יפשע"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayWearOne (hasBoth chisdaFirst : Bool) := hasBoth || !chisdaFirst
abbrev mitzvotDone (hand head : Bool) : Nat := (if hand then 1 else 0) + (if head then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 4 = ["אמר", "רב", "חסדא", "לא"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 4 = ["אבל", "אין", "לו", "מעכבת"]) ∧
    (mayWearOne b c = false ↔ b = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 24).take 10 = ["מאן", "דלית", "ליה", "תרי", "מצות", "חד", "מצוה", "נמי", "לא", "ליעביד"]) ∧
    (mitzvotDone false true = 1 ∧ mitzvotDone true false = 1 ∧ mitzvotDone true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandPhylacteriesWithoutTheHead
