import VerifiedTalmud.Catalog
/-! 60b:21. Each of the four examples explicitly pairs women sharing one presumptive status. The count concerns the wording of the baraita. Use the continuation on 61a. With no independent evidence and the source among the group, one is excluded only if another has the stronger presumption. Equal statuses leave both candidates. -/
namespace Talmud.EqualPresumptionsInTheSharedBed
open Catalog

def words : List String := ["היו", "שתיהן", "עוברות", "שתיהן", "מניקות", "שתיהן", "זקנות", "שתיהן", "בתולות", "זו", "היא", "ששנינו", "לא", "היו", "ראויות", "לראות", "רואין"]

abbrev possible148 (self other : Bool) := self || !other

theorem textualCase  :
    ((words.drop 0).take 5 = ["היו", "שתיהן", "עוברות", "שתיהן", "מניקות"] ∧
     (words.drop 5).take 4 = ["שתיהן", "זקנות", "שתיהן", "בתולות"]) ∧
    ((words.filter (· == "שתיהן")).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 12).take 5 = ["לא", "היו", "ראויות", "לראות", "רואין"]) ∧
    ((possible148 a b && possible148 b a) = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EqualPresumptionsInTheSharedBed
