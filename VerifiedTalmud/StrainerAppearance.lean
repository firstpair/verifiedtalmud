import VerifiedTalmud.Catalog
/-! 139b:17–18. The flag records that the arrangement looks like a strainer. The answer given to Ravina is that the household of Rav Pappa did not value those drops. The questioner, Rav Aḥa of Difti, has no catalog entry. -/
namespace Talmud.StrainerAppearance
open Catalog

def paragraph17 : List String := ["אמר", "רב", "פפא", "לא", "ניהדק", "איניש", "צינייתא", "בפומיה", "דכוזני", "דחביתא", "משום", "דמיחזי", "כמשמרת"]
def paragraph18 : List String := ["דבי", "רב", "פפא", "שאפו", "שיכרא", "ממנא", "למנא", "אמר", "ליה", "רב", "אחא", "מדיפתי", "לרבינא", "האיכא", "ניצוצות", "ניצוצות", "לבי", "רב", "פפא", "לא", "חשיבי:"]

def words : List String := paragraph17 ++ paragraph18
abbrev barred (looksLikeStrainer : Bool) := looksLikeStrainer
abbrev concern (sparksCount : Bool) := sparksCount

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «ravina-(i)» then decide ((words.drop 25).take 1 = ["לרבינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 3 = ["משום", "דמיחזי", "כמשמרת"]) ∧
    (barred s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 28).take 6 = ["ניצוצות", "לבי", "רב", "פפא", "לא", "חשיבי:"]) ∧
    (concern v = false ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.StrainerAppearance
