import VerifiedTalmud.Catalog
/-! 34b:11–12. Use ordinal scores for this choice alone. Rank the Torah obligation first and certainty second. The nontrivial case is a possible opportunity to hear the shofar. An unavailable shofar is outside the comparison. -/
namespace Talmud.TheTwoTownsAndUncertainShofar
open Catalog

def paragraph11 : List String := ["ומצוה", "בתוקעין", "יותר", "מן", "המברכין", "כיצד", "שתי", "עיירות", "באחת", "תוקעין", "ובאחת", "מברכין", "הולכין", "למקום", "שתוקעין", "ואין", "הולכין", "למקום", "שמברכין"]
def paragraph12 : List String := ["פשיטא", "הא", "דאורייתא", "הא", "דרבנן", "לא", "צריכא", "דאף", "על", "גב", "דהא", "ודאי", "והא", "ספק:"]

def words : List String := paragraph11 ++ paragraph12
inductive Town where | shofar | blessings deriving DecidableEq
open Town
abbrev priority (t : Town) (certain : Bool) : Nat := (if t = shofar then 2 else 0) + (if certain then 1 else 0)

theorem textualCase  :
    ((words.drop 8).take 4 = ["באחת", "תוקעין", "ובאחת", "מברכין"] ∧
     (words.drop 12).take 7 = ["הולכין", "למקום", "שתוקעין", "ואין", "הולכין", "למקום", "שמברכין"]) ∧
    (priority shofar true > priority blessings true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 20).take 4 = ["הא", "דאורייתא", "הא", "דרבנן"] ∧
     (words.drop 26).take 7 = ["דאף", "על", "גב", "דהא", "ודאי", "והא", "ספק:"]) ∧
    (priority shofar c > priority blessings true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheTwoTownsAndUncertainShofar
