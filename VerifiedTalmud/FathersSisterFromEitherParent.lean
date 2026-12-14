import VerifiedTalmud.Catalog
/-! 54b:16–18. The first flag marks an analogy drawn from one’s sister; the second marks a relation through the mother. The analogy from the uncle’s wife reaches only relations through the father. The flags mark a relation through the father and through the mother. The verse makes him liable in either case, so the analogies are not needed. -/
namespace Talmud.FathersSisterFromEitherParent
open Catalog

def paragraph16 : List String := ["נראה", "למי", "דומה", "דנין", "איסור", "הבא", "מאליו", "מאיסור", "הבא", "מאליו", "ואל", "תוכיח", "דודתו", "שאין", "איסור", "הבא", "מאליו"]
def paragraph17 : List String := ["או", "כלך", "לדרך", "זה", "דנין", "קרובי", "האב", "מקרובי", "האב", "ואל", "תוכיח", "אחותו", "שקרובי", "עצמו"]
def paragraph18 : List String := ["תלמוד", "לומר", "ערות", "אחות", "אביך", "לא", "תגלה", "בין", "מן", "האב", "בין", "מן", "האם", "ערות", "אחות", "אמך", "לא", "תגלה", "בין", "מן", "האב", "בין", "מן", "האם"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev analogyResult (fromSister viaMother : Bool) : Bool := fromSister || !viaMother
abbrev liableFor (fromFather fromMother : Bool) : Bool := fromFather || fromMother

theorem textualCase (m : Bool) :
    ((words.drop 3).take 10 = ["דנין", "איסור", "הבא", "מאליו", "מאיסור", "הבא", "מאליו", "ואל", "תוכיח", "דודתו"] ∧
     (words.drop 21).take 8 = ["דנין", "קרובי", "האב", "מקרובי", "האב", "ואל", "תוכיח", "אחותו"]) ∧
    (analogyResult true m = true ∧ (analogyResult false m = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f m : Bool) :
    ((words.drop 33).take 11 = ["ערות", "אחות", "אביך", "לא", "תגלה", "בין", "מן", "האב", "בין", "מן", "האם"]) ∧
    (liableFor f m = true ↔ f = true ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.FathersSisterFromEitherParent
