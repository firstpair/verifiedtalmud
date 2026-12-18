import VerifiedTalmud.Catalog
/-! 15a:12–13. Only divide the sprinklings; the flag says whether blood is split above and below. Not found. -/
namespace Talmud.HalfAboveHalfBelow
open Catalog

def paragraph12 : List String := ["התם", "פיסוק", "מתנות", "בעלמא", "היא", "וניתיב", "אחת", "שהיא", "שתים", "למטה", "כמעשה", "עולה", "שתים", "שהן", "שתים", "למעלה", "כמעשה", "חטאת"]
def paragraph13 : List String := ["לא", "מצינו", "דמים", "שחציין", "למעלה", "וחציין", "למטה", "ולא", "והתנן", "הזה", "ממנו", "אחת", "למעלה", "ושבע", "למטה"]

def words : List String := paragraph12 ++ paragraph13
abbrev found2704 (split : Bool) : Bool := !split

theorem textualCase  :
    ((words.drop 0).take 5 = ["התם", "פיסוק", "מתנות", "בעלמא", "היא"]) ∧
    (found2704 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["לא", "מצינו", "דמים", "שחציין", "למעלה", "וחציין", "למטה"]) ∧
    (found2704 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfAboveHalfBelow
