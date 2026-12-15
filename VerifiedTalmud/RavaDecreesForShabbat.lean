import VerifiedTalmud.Catalog
/-! 141a:15–17. The first flag marks sitting at the entrance where only a side post marks the alley, the second that an object may roll out; one might then bring it back from the public domain. The first flag marks stuffing the rag, the second the risk of squeezing liquid from it; with both it is forbidden. -/
namespace Talmud.RavaDecreesForShabbat
open Catalog

def paragraph15 : List String := ["אמר", "רבא", "לא", "ליתיב", "איניש", "אפומיה", "דליחייא", "דילמא", "מיגנדרא", "ליה", "חפץ", "ואתי", "לאתויי"]
def paragraph16 : List String := ["ואמר", "רבא", "לא", "ליצדד", "איניש", "כובא", "דילמא", "אתי", "לאשוויי", "גומות"]
def paragraph17 : List String := ["ואמר", "רבא", "לא", "ליהדוק", "איניש", "אודרא", "בפומא", "דשישא", "דילמא", "אתי", "לידי", "סחיטה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev mayNotSitAtEntrance (atAlleyEntrance objectMayRoll : Bool) := atAlleyEntrance && objectMayRoll
abbrev mayNotStuffRag (ragInJugMouth mayWring : Bool) := ragInJugMouth && mayWring

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["דילמא", "מיגנדרא", "ליה", "חפץ", "ואתי", "לאתויי"]) ∧
    (mayNotSitAtEntrance true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 4 = ["דילמא", "אתי", "לידי", "סחיטה"]) ∧
    (mayNotStuffRag true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RavaDecreesForShabbat
