import VerifiedTalmud.Catalog
/-! 60b:7–8. For this year or today use the remainder until the period boundary. For one day use the entire interval from the vow. Measure both alternatives in equal units. Two assignments agree on the explicit wording. Within a positive period only an utterance after the boundary separates their predictions for day alone. -/
namespace Talmud.ADayAndTheRestOfToday
open Catalog

def paragraph7 : List String := ["שנה", "זו", "אסור", "בכל", "השנה", "כולה:"]
def paragraph8 : List String := ["איבעיא", "להו", "אמר", "קונם", "יין", "שאני", "טועם", "יום", "מאי", "דיניה", "כהיום", "או", "כיום", "אחד"]

def words : List String := paragraph7 ++ paragraph8
def context60bp9 : List String := ["ת\"ש", "ממתניתין", "קונם", "יין", "שאני", "טועם", "היום", "אין", "אסור", "אלא", "עד", "שתחשך", "הא", "יום", "כיום", "אחד", "דמי"]
def context60bp10 : List String := ["אימא", "סיפא", "אמר", "יום", "אחד", "אסור", "מיום", "ליום", "הא", "יום", "כהיום", "דמי", "אלא", "מהא", "ליכא", "למשמע", "מינה"]
inductive Phrase where
  | thisPeriod | onePeriod | bare
  deriving DecidableEq
def duration (calendarDefault : Bool) (elapsed full : Nat) : Phrase → Nat
  | .thisPeriod => full - elapsed
  | .onePeriod => full
  | .bare => if calendarDefault then full - elapsed else full

theorem textualCase (past len : Nat) :
    ((words.drop 0).take 6 = ["שנה", "זו", "אסור", "בכל", "השנה", "כולה:"] ∧
     (words.drop 9).take 5 = ["קונם", "יין", "שאני", "טועם", "יום"]) ∧
    (((context60bp9.drop 6).take 6 = ["היום", "אין", "אסור", "אלא", "עד", "שתחשך"] ∧ (context60bp10.drop 3).take 5 = ["יום", "אחד", "אסור", "מיום", "ליום"]) ∧ (past ≤ len → duration true past len .thisPeriod + past = duration true past len .onePeriod)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [duration]
  omega

theorem consequence (past len : Nat) :
    ((words.drop 16).take 4 = ["כהיום", "או", "כיום", "אחד"]) ∧
    (((context60bp9.drop 6).take 6 = ["היום", "אין", "אסור", "אלא", "עד", "שתחשך"] ∧ (context60bp10.drop 3).take 5 = ["יום", "אחד", "אסור", "מיום", "ליום"] ∧ (context60bp10.drop 12).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה"]) ∧ (past < len → duration true past len .thisPeriod = duration false past len .thisPeriod ∧ duration true past len .onePeriod = duration false past len .onePeriod ∧ (duration true past len .bare ≠ duration false past len .bare ↔ 0 < past))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [duration]
  omega

end Talmud.ADayAndTheRestOfToday
