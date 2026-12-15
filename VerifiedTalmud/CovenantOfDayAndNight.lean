import VerifiedTalmud.Catalog
/-! 31b:12. Without circumcision the Holy One would not have created His world. The flags mark the covenant and the ordinances of heaven and earth. “If My covenant be not day and night, I would not have appointed the ordinances of heaven and earth” (Jeremiah 33:25). The flag marks the covenant. -/
namespace Talmud.CovenantOfDayAndNight
open Catalog

def words : List String := ["דבר", "אחר", "גדולה", "מילה", "שאלמלא", "היא", "לא", "ברא", "הקב\"ה", "את", "עולמו", "שנאמר", "כה", "אמר", "ה'", "אם", "לא", "בריתי", "יומם", "ולילה", "חקות", "שמים", "וארץ", "לא", "שמתי", "(ירמיהו", "לג,", "כה)"]

abbrev created (covenant : Bool) (heavenEarth : Bool) : Bool := covenant && heavenEarth
abbrev greatness (covenant : Bool) : Nat := if covenant then 1 else 0

theorem textualCase (h : Bool) :
    ((words.drop 2).take 9 = ["גדולה", "מילה", "שאלמלא", "היא", "לא", "ברא", "הקב\"ה", "את", "עולמו"]) ∧
    (created false h = false ∧ created true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    ((words.drop 15).take 10 = ["אם", "לא", "בריתי", "יומם", "ולילה", "חקות", "שמים", "וארץ", "לא", "שמתי"]) ∧
    (greatness true = 1 ∧ created c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CovenantOfDayAndNight
