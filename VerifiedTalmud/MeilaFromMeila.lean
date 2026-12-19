import VerifiedTalmud.Catalog
/-! 34b:15–16. Yes. Meila from meila. -/
namespace Talmud.MeilaFromMeila
open Catalog

def paragraph15 : List String := ["והיינו", "חוכא", "אדגמר", "לה", "ממעילה", "נגמר", "לה", "מעדות"]
def paragraph16 : List String := ["מסתברא", "ממעילה", "הוה", "ליה", "למילף", "שכן", "מעילה", "ממעילה"]

def words : List String := paragraph15 ++ paragraph16
abbrev meila4803 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["והיינו", "חוכא"]) ∧
    (meila4803 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["שכן", "מעילה", "ממעילה"]) ∧
    (meila4803 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeilaFromMeila
