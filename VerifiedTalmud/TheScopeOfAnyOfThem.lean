import VerifiedTalmud.Catalog
/-! 3a:11–12. The text expects a shorter conditional if the nearby group were intended. This is a grammatical objection. The second objection contrasts permission in advance with wording about an act already completed. The paragraph closes with a difficulty. -/
namespace Talmud.TheScopeOfAnyOfThem
open Catalog

def paragraph11 : List String := ["חוץ", "מחרש", "שוטה", "וקטן", "דאפילו", "דיעבד", "נמי", "לא", "שמא", "ישהו", "ושמא", "ידרסו", "ושמא", "יחלידו", "וכולן", "ששחטו", "אהייא", "אילימא", "אחרש", "שוטה", "וקטן", "עלה", "קאי", "ואם", "שחטו", "מבעי", "ליה"]
def paragraph12 : List String := ["אלא", "אכותי", "הא", "אמרת", "אפילו", "יוצא", "ונכנס", "שחיט", "לכתחלה", "קשיא"]

def words : List String := paragraph11 ++ paragraph12
inductive Candidate where | precedingGroup | samaritan deriving DecidableEq
inductive Objection where | wording | timing deriving DecidableEq
abbrev objection : Candidate → Objection | .precedingGroup => .wording | .samaritan => .timing

theorem textualCase  :
    ((words.drop 14).take 3 = ["וכולן", "ששחטו", "אהייא"] ∧
     (words.drop 21).take 6 = ["עלה", "קאי", "ואם", "שחטו", "מבעי", "ליה"]) ∧
    (objection .precedingGroup = .wording ∧ paragraph11.contains "וכולן" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 2 = ["אלא", "אכותי"] ∧
     (words.drop 35).take 2 = ["לכתחלה", "קשיא"]) ∧
    (objection .samaritan ≠ objection .precedingGroup ∧ paragraph12.getLast? = some "קשיא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheScopeOfAnyOfThem
