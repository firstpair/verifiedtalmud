import VerifiedTalmud.Catalog
/-! 9a:6–7. “Fourteen days” are written together with “seven days and seven days”; the repetition shows that the two weeks were separate, the dedication and the festival. The first flag marks part of the Temple building, the second a mitzva to finish it promptly. Any part of the building may not be deferred. -/
namespace Talmud.FourteenDaysForTheTemple
open Catalog

def paragraph6 : List String := ["שיורי", "בנין", "בהמ\"ק", "לא", "משיירינן", "איבעי", "ליה", "לשיורי", "באמה", "כליא", "עורב"]
def paragraph7 : List String := ["אמה", "כליא", "עורב", "צורך", "בנין", "הבית", "הוא", "אלא", "מדמייתר", "קרא", "מכדי", "כתיב", "ארבעה", "עשר", "יום", "שבעת", "ימים", "ושבעת", "ימים", "למה", "לי", "שמע", "מינה", "הני", "לחוד", "והני", "לחוד"]

def words : List String := paragraph6 ++ paragraph7
abbrev dedicationDays (first second : Nat) : Nat := first + second
abbrev mayDefer (templeBuilding : Bool) (mitzva : Bool) : Bool := !templeBuilding && !mitzva

theorem textualCase (n : Nat) :
    ((words.drop 23).take 7 = ["ארבעה", "עשר", "יום", "שבעת", "ימים", "ושבעת", "ימים"]) ∧
    (dedicationDays 7 n = 14 → n = 7) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [dedicationDays] at h
  omega

theorem consequence (m : Bool) :
    ((words.drop 0).take 5 = ["שיורי", "בנין", "בהמ\"ק", "לא", "משיירינן"]) ∧
    (mayDefer true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FourteenDaysForTheTemple
