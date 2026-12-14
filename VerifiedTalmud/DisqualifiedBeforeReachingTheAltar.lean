import VerifiedTalmud.Catalog
/-! 84a:14–15. “This” excludes them: their disqualification arose before they entered the sanctuary (second flag), so they descend; the first flag marks a disqualification that arose in sanctity. After the verse includes, it excludes those whose disqualification did not arise in sanctity; an item disqualified only in the holy place does not descend. -/
namespace Talmud.DisqualifiedBeforeReachingTheAltar
open Catalog

def paragraph14 : List String := ["יכול", "שאני", "מרבה", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "ואתנן", "ומחיר", "וכלאים", "וטרפה", "ויוצא", "דופן", "ת\"ל", "זאת"]
def paragraph15 : List String := ["ומה", "ראית", "לרבות", "את", "אלו", "ולהוציא", "את", "אלו", "אחר", "שריבה"]

def words : List String := paragraph14 ++ paragraph15
abbrev descends (disqualifiedInHoly disqualifiedBefore : Bool) := disqualifiedBefore && !disqualifiedInHoly

theorem textualCase (b : Bool) :
    ((words.drop 0).take 5 = ["יכול", "שאני", "מרבה", "הרובע", "והנרבע"]) ∧
    (descends false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 15).take 5 = ["ומה", "ראית", "לרבות", "את", "אלו"]) ∧
    (descends true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DisqualifiedBeforeReachingTheAltar
