import VerifiedTalmud.Catalog
/-! 29b:11–12. Compare slaughter with the remaining stages as a block. Track absence of a competing place defect. Each ordering includes a place defect that defeats the required condition. -/
namespace Talmud.TheOrderOfTimeAndPlaceIntentions
open Catalog

def paragraph11 : List String := ["כיצד", "קרב", "המתיר", "כמצותו", "שחט", "בשתיקה", "קבל", "והלך", "וזרק", "חוץ", "לזמנו", "או", "ששחט", "חוץ", "לזמנו", "וקבל", "והלך", "וזרק", "בשתיקה", "או", "ששחט", "וקבל", "והלך", "וזרק", "חוץ", "לזמנו", "זהו", "שמקריב", "המתיר", "כמצותו"]
def paragraph12 : List String := ["כיצד", "לא", "קרב", "המתיר", "כמצותו", "שחט", "חוץ", "למקומו", "קבל", "והלך", "וזרק", "חוץ", "לזמנו", "או", "ששחט", "חוץ", "לזמנו", "קבל", "והלך", "וזרק", "חוץ", "למקומו", "או", "ששחט", "וקבל", "והלך", "וזרק", "חוץ", "למקומו", "(ולזמנו)"]

def words : List String := paragraph11 ++ paragraph12
inductive Intent where | silent | time | place deriving DecidableEq
abbrev intact (a b : Intent) := a ≠ .place ∧ b ≠ .place

theorem textualCase  :
    ((words.drop 4).take 7 = ["שחט", "בשתיקה", "קבל", "והלך", "וזרק", "חוץ", "לזמנו"] ∧
     (words.drop 11).take 8 = ["או", "ששחט", "חוץ", "לזמנו", "וקבל", "והלך", "וזרק", "בשתיקה"]) ∧
    (intact .silent .time ∧ intact .time .silent) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 8 = ["שחט", "חוץ", "למקומו", "קבל", "והלך", "וזרק", "חוץ", "לזמנו"] ∧
     (words.drop 43).take 9 = ["או", "ששחט", "חוץ", "לזמנו", "קבל", "והלך", "וזרק", "חוץ", "למקומו"]) ∧
    (¬ intact .place .time ∧ ¬ intact .time .place) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOrderOfTimeAndPlaceIntentions
