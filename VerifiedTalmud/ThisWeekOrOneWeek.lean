import VerifiedTalmud.Catalog
/-! 60a:4–6. For the rest of the week, four days, with the coming Shabbat counted to the week that passed. A full seven days, from day to day, whatever day he vowed on. -/
namespace Talmud.ThisWeekOrOneWeek
open Catalog

def paragraph4 : List String := ["מתני׳", "קונם", "יין", "שאני", "טועם", "היום", "אינו", "אסור", "אלא", "עד", "שתחשך", "שבת", "זו", "אסור", "בכל", "השבת", "ושבת", "שעברה", "חדש", "זה", "אסור", "בכל", "החדש", "ור\"ח", "להבא"]
def paragraph5 : List String := ["שנה", "זו", "אסור", "בכל", "השנה", "וראש", "השנה", "לעתיד", "לבא", "שבוע", "זה", "אסור", "בכל", "השבוע", "ושביעית", "שעברה"]
def paragraph6 : List String := ["ואם", "אמר", "יום", "אחד", "שבת", "אחת", "חדש", "אחד", "שנה", "אחת", "שבוע", "אחד", "אסור", "מיום", "ליום"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev forbiddenDays (saidThis : Bool) (unitDays elapsed : Nat) : Nat := if saidThis then unitDays - elapsed else unitDays

theorem textualCase  :
    ((words.drop 11).take 7 = ["שבת", "זו", "אסור", "בכל", "השבת", "ושבת", "שעברה"]) ∧
    (forbiddenDays true 7 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 15 = ["ואם", "אמר", "יום", "אחד", "שבת", "אחת", "חדש", "אחד", "שנה", "אחת", "שבוע", "אחד", "אסור", "מיום", "ליום"]) ∧
    (forbiddenDays false 7 3 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisWeekOrOneWeek
