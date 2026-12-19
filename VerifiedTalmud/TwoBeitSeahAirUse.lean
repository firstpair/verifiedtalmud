import VerifiedTalmud.Catalog
/-! 25a:1–3. Two seah. Two seah. -/
namespace Talmud.TwoBeitSeahAirUse
open Catalog

def paragraph1 : List String := ["אלא", "בית", "סאתים"]
def paragraph2 : List String := ["משום", "דהוי", "דירה", "שתשמישיה", "לאויר", "וכל", "דירה", "שתשמישיה", "לאויר", "אין", "מטלטלין", "בו", "אלא", "סאתים"]
def paragraph3 : List String := ["ת\"ש", "שבת", "בתל", "שהוא", "גבוה", "עשרה", "והוא", "מארבע", "אמות", "עד", "בית", "סאתים", "וכן", "בנקע", "שהוא", "עמוק", "עשרה", "והוא", "מארבע", "אמות", "עד", "בית", "סאתים", "וכן", "קמה", "קצורה", "ושבולות", "מקיפות", "אותה", "מהלך", "את", "כולה", "וחוצה", "לה", "אלפים", "אמה", "אע\"ג", "דקאזיל", "ואתי", "התם", "נמי", "דעביד", "ליה", "בהוצא", "ודפנא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev seah5294 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "בית", "סאתים"]) ∧
    (seah5294 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["וכל", "דירה", "שתשמישיה", "לאויר", "אין", "מטלטלין", "בו", "אלא", "סאתים"]) ∧
    (seah5294 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBeitSeahAirUse
