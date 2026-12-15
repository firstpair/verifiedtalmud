import VerifiedTalmud.Catalog
/-! 12a:7–9. Hold the death clause apart. The question interprets refusal as distinct from ending marriage to the original husband. The reply reads divorce and refusal of the husband as two separate entries. This removes the proposed proof about the levir. -/
namespace Talmud.TwoKindsOfDissolutionAndTheRivalWife
open Catalog

def paragraph7 : List String := ["גזירה", "משום", "צרת", "בתו", "ממאנת", "וצרת", "בתו", "ממאנת", "מי", "אסירא", "והתנן", "וכולן", "אם", "מתו", "או", "מיאנו", "צרותיהן", "מותרות"]
def paragraph8 : List String := ["דמיאנה", "במאן", "אילימא", "דמיאנה", "בבעל", "היינו", "גרושה", "אלא", "לאו", "ביבם"]
def paragraph9 : List String := ["לא", "לעולם", "בבעל", "ותרי", "גווני", "גירושין", "ומ\"ש", "כי", "מיאנה", "בבעל", "דעקרינהו", "לנשואין"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
inductive Mode where | divorce | refuseHusband | refuseLevir deriving DecidableEq
open Mode
abbrev cited (broad : Bool) (m : Mode) := m = divorce ∨ m = (if broad then refuseLevir else refuseHusband)

theorem textualCase  :
    ((words.drop 11).take 7 = ["וכולן", "אם", "מתו", "או", "מיאנו", "צרותיהן", "מותרות"] ∧
     (words.drop 25).take 3 = ["אלא", "לאו", "ביבם"]) ∧
    (cited true refuseLevir ∧ ¬ cited false refuseLevir) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Mode) :
    ((words.drop 28).take 6 = ["לא", "לעולם", "בבעל", "ותרי", "גווני", "גירושין"] ∧
     (words.drop 38).take 2 = ["דעקרינהו", "לנשואין"]) ∧
    (cited false m ↔ m ≠ refuseLevir) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoKindsOfDissolutionAndTheRivalWife
