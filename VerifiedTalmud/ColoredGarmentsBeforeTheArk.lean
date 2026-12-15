import VerifiedTalmud.Catalog
/-! 24b:15–17. The first flag says he insists on a particular color, the second that he is suspected of heresy. Whoever insists may not lead the service even in white. Same flags. The Gemara fears that heresy has entered him, so suspicion alone bars him. -/
namespace Talmud.ColoredGarmentsBeforeTheArk
open Catalog

def paragraph15 : List String := ["מתני׳", "האומר", "איני", "עובר", "לפני", "התיבה", "בצבועין", "אף", "בלבנים", "לא", "יעבור", "בסנדל", "איני", "עובר", "אף", "יחף", "לא", "יעבור"]
def paragraph16 : List String := ["העושה", "תפלתו", "עגולה", "סכנה", "ואין", "בה", "מצוה", "נתנה", "על", "מצחו", "או", "על", "פס", "ידו", "הרי", "זו", "דרך", "המינות", "ציפן", "זהב", "ונתנה", "על", "בית", "אונקלי", "שלו", "ה\"ז", "דרך", "החיצונים:"]
def paragraph17 : List String := ["גמ׳", "מ\"ט", "חיישינן", "שמא", "מינות", "נזרקה", "בו:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev mayLead (insistsOnColor heresySuspect : Bool) : Bool := !insistsOnColor && !heresySuspect

theorem textualCase (h : Bool) :
    ((words.drop 2).take 9 = ["איני", "עובר", "לפני", "התיבה", "בצבועין", "אף", "בלבנים", "לא", "יעבור"]) ∧
    (mayLead true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (i : Bool) :
    ((words.drop 49).take 3 = ["שמא", "מינות", "נזרקה"]) ∧
    (mayLead i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ColoredGarmentsBeforeTheArk
