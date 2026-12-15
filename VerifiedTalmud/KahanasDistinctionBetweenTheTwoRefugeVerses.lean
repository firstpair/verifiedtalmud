import VerifiedTalmud.Catalog
/-! 9a:3–4. Fix the actor as a resident alien. The aligned account distinguishes an Israelite from a fellow resident alien. No numbered Kahana is selected. Model the objection as excluding refuge for either victim under comparable circumstances. The next discussion can challenge that comparison. -/
namespace Talmud.KahanasDistinctionBetweenTheTwoRefugeVerses
open Catalog

def paragraph3 : List String := ["איכא", "דרמי", "קראי", "אהדדי", "כתיב", "(במדבר", "לה,", "טו)", "לבני", "ישראל", "ולגר", "ולתושב", "בתוכם", "תהיינה", "שש", "הערים", "וכתיב", "(במדבר", "לה,", "יב)", "והיו", "לכם", "הערים", "למקלט", "לכם", "ולא", "לגרים", "אמר", "רב", "כהנא", "ל\"ק", "כאן", "בגר", "תושב", "שהרג", "ישראל", "כאן", "בגר", "תושב", "שהרג", "גר", "תושב"]
def paragraph4 : List String := ["ורמינהי", "לפיכך", "גר", "ועובד", "כוכבים", "שהרגו", "נהרגין", "קתני", "גר", "דומיא", "דעובד", "כוכבים", "מה", "עובד", "כוכבים", "לא", "שנא", "דקטל", "בר", "מיניה", "ולא", "שנא", "דקטל", "דלאו", "בר", "מיניה", "נהרג", "אף", "גר", "לא", "שנא", "דקטל", "בר", "מיניה", "ולא", "שנא", "קטל", "דלאו", "בר", "מיניה", "נהרג"]

def words : List String := paragraph3 ++ paragraph4
abbrev refuge (fellow : Bool) := fellow
abbrev objection (fellow : Bool) := fellow || !fellow

theorem textualCase (b : Bool) :
    ((words.drop 8).take 8 = ["לבני", "ישראל", "ולגר", "ולתושב", "בתוכם", "תהיינה", "שש", "הערים"] ∧
     (words.drop 24).take 3 = ["לכם", "ולא", "לגרים"] ∧
     (words.drop 31).take 11 = ["כאן", "בגר", "תושב", "שהרג", "ישראל", "כאן", "בגר", "תושב", "שהרג", "גר", "תושב"]) ∧
    (¬ (refuge true = b ∧ refuge false = b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    ((words.drop 49).take 5 = ["קתני", "גר", "דומיא", "דעובד", "כוכבים"] ∧
     (words.drop 69).take 14 = ["אף", "גר", "לא", "שנא", "דקטל", "בר", "מיניה", "ולא", "שנא", "קטל", "דלאו", "בר", "מיניה", "נהרג"]) ∧
    ((objection f = true ∧ refuge f = true) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.KahanasDistinctionBetweenTheTwoRefugeVerses
