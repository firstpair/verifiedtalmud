import VerifiedTalmud.Catalog
/-! 21b:5. For Rabbi Shimon ben Elazar’s stated concern assume no independent sharecropping explanation. Work denotes labor during the intermediate days. The objection applies the same defense to both tenants. Hold public association and labor fixed, leaving any later distinction open. -/
namespace Talmud.TheSharecropperReplyAppliedTwice
open Catalog

def words : List String := ["תניא", "ר\"ש", "בן", "אלעזר", "אומר", "לא", "ישכיר", "אדם", "שדהו", "לכותי", "מפני", "שנקראת", "על", "שמו", "וכותי", "זה", "עושה", "בו", "מלאכה", "בחוש\"מ", "אבל", "עובד", "כוכבים", "מאי", "שרי", "דאמרי", "אריסא", "אריסותיה", "עביד", "א\"ה", "כותי", "נמי", "אמרי", "אריסא", "אריסותיה", "עביד"]

abbrev suspicion (named work independent : Bool) := named && work && !independent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (n w : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 5).take 9 = ["לא", "ישכיר", "אדם", "שדהו", "לכותי", "מפני", "שנקראת", "על", "שמו"] ∧
     (words.drop 14).take 6 = ["וכותי", "זה", "עושה", "בו", "מלאכה", "בחוש\"מ"]) ∧
    (suspicion n w false = true ↔ n = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 25).take 4 = ["דאמרי", "אריסא", "אריסותיה", "עביד"] ∧
     (words.drop 30).take 6 = ["כותי", "נמי", "אמרי", "אריסא", "אריסותיה", "עביד"]) ∧
    (suspicion true true a ≠ suspicion true true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheSharecropperReplyAppliedTwice
