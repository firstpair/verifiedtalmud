import VerifiedTalmud.Catalog
/-! 68a:7–9. Assume no twilight examination and encode ritual purity as true. Distinguish the intervening presumption from the separate rule for items handled. For the later finding of impurity use the shorter of twenty-four hours and time since examination. In the stated fixed-cycle case use the moment of finding. -/
namespace Talmud.TheSeventhMorningAndTheLaterExamination
open Catalog

def paragraph7 : List String := ["מתני׳", "נדה", "שבדקה", "עצמה", "יום", "שביעי", "שחרית", "ומצאה", "טהורה", "ובין", "השמשות", "לא", "הפרישה", "ולאחר", "ימים", "בדקה", "ומצאה", "טמאה", "הרי", "היא", "בחזקת", "טהורה"]
def paragraph8 : List String := ["בדקה", "עצמה", "ביום", "שביעי", "שחרית", "ומצאה", "טמאה", "ובין", "השמשות", "לא", "הפרישה", "ולאחר", "זמן", "בדקה", "ומצאה", "טהורה", "הרי", "זו", "בחזקת", "טמאה"]
def paragraph9 : List String := ["ומטמאה", "מעת", "לעת", "ומפקידה", "לפקידה", "ואם", "יש", "לה", "וסת", "דיה", "שעתה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev presumptive (morning later : Bool) := if morning == later then later else morning
abbrev hours (fixedCycle : Bool) (elapsed : Nat) := if fixedCycle then 0 else min 24 elapsed

theorem textualCase  :
    ((words.drop 7).take 6 = ["ומצאה", "טהורה", "ובין", "השמשות", "לא", "הפרישה"] ∧
     (words.drop 18).take 4 = ["הרי", "היא", "בחזקת", "טהורה"] ∧
     (words.drop 38).take 4 = ["הרי", "זו", "בחזקת", "טמאה"]) ∧
    (presumptive true false = true ∧ presumptive false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 42).take 11 = ["ומטמאה", "מעת", "לעת", "ומפקידה", "לפקידה", "ואם", "יש", "לה", "וסת", "דיה", "שעתה"]) ∧
    (hours true n = 0 ∧ hours false n ≤ 24 ∧ (hours false n = 24 ↔ 24 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [hours]
  <;> omega

end Talmud.TheSeventhMorningAndTheLaterExamination
