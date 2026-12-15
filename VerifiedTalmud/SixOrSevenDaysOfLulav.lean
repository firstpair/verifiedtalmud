import VerifiedTalmud.Catalog
/-! 42b:5–7. Six or seven; Hallel and rejoicing eight. When the first festival day falls on Shabbat; otherwise six. -/
namespace Talmud.SixOrSevenDaysOfLulav
open Catalog

def paragraph5 : List String := ["מתני׳", "לולב", "וערבה", "ששה", "ושבעה", "ההלל", "והשמחה", "שמונה", "סוכה", "וניסוך", "המים", "שבעה", "החליל", "חמשה", "וששה"]
def paragraph6 : List String := ["לולב", "שבעה", "כיצד", "יו\"ט", "הראשון", "של", "חג", "שחל", "להיות", "בשבת", "לולב", "שבעה", "ושאר", "כל", "הימים", "ששה"]
def paragraph7 : List String := ["ערבה", "שבעה", "כיצד", "יום", "השביעי", "של", "ערבה", "שחל", "להיות", "בשבת", "ערבה", "שבעה", "ושאר", "כל", "הימים", "ששה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev days (firstOnShabbat : Bool) : Nat := if firstOnShabbat then 7 else 6

theorem textualCase  :
    ((words.drop 1).take 7 = ["לולב", "וערבה", "ששה", "ושבעה", "ההלל", "והשמחה", "שמונה"]) ∧
    (days true + 1 = 8 ∧ days false = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 10 = ["לולב", "שבעה", "כיצד", "יו\"ט", "הראשון", "של", "חג", "שחל", "להיות", "בשבת"]) ∧
    (days true = 7 ∧ days false = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixOrSevenDaysOfLulav
