import VerifiedTalmud.Catalog
/-! 36b:13–16. The first flag marks a shevut act, the second food preparation, the only difference between Festival and Shabbat. Climbing is a shevut decree lest one detach a branch, so it is forbidden on a Festival too. Acts: 0 climbing, 1 riding, 2 swimming. Decrees: 1 lest one detach, 3 lest one make a swimmer’s barrel. Climbing maps to 1 and swimming to 3. -/
namespace Talmud.DecreesBehindTheShevutProhibitions
open Catalog

def paragraph13 : List String := ["גמ׳", "לא", "עולין", "באילן", "גזרה", "שמא", "יתלוש"]
def paragraph14 : List String := ["ולא", "רוכבין", "על", "גבי", "בהמה", "גזרה", "שמא", "יצא", "חוץ", "לתחום", "שמע", "מינה", "תחומין", "דאורייתא", "אלא", "גזרה", "שמא", "יחתוך", "זמורה"]
def paragraph15 : List String := ["ולא", "שטין", "על", "פני", "המים", "גזרה", "שמא", "יעשה", "חבית", "של", "שייטין:"]
def paragraph16 : List String := ["ולא", "מטפחין", "ולא", "מספקין", "ולא", "מרקדין:", "גזרה", "שמא", "יתקן", "כלי", "שיר:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev forbiddenOnFestival (shevut foodPrep : Bool) : Bool := shevut && !foodPrep
abbrev decreeFor (act : Nat) : Nat := if act = 0 then 1 else if act = 2 then 3 else 0

theorem textualCase (s : Bool) :
    ((words.drop 1).take 6 = ["לא", "עולין", "באילן", "גזרה", "שמא", "יתלוש"]) ∧
    (forbiddenOnFestival true false = true ∧ forbiddenOnFestival s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 26).take 9 = ["ולא", "שטין", "על", "פני", "המים", "גזרה", "שמא", "יעשה", "חבית"]) ∧
    (decreeFor 0 = 1 ∧ decreeFor 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DecreesBehindTheShevutProhibitions
