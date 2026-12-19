import VerifiedTalmud.Catalog
/-! 24b:11–14. Year round. Trusted. -/
namespace Talmud.JudeaTrustedYearRound
open Catalog

def paragraph11 : List String := ["האונן", "ומחוסר", "כפורים", "כו':", "מאי", "טעמא", "כיון", "דעד", "האידנא", "הוו", "אסירי", "אצרכינהו", "רבנן", "טבילה:"]
def paragraph12 : List String := ["מתני׳", "חומר", "בתרומה", "שביהודה", "נאמנין", "על", "טהרת", "יין", "ושמן", "כל", "ימות", "השנה", "ובשעת", "הגיתות", "והבדים", "אף", "על", "התרומה"]
def paragraph13 : List String := ["עברו", "הגיתות", "והבדים", "והביאו", "לו", "חבית", "של", "יין", "של", "תרומה", "לא", "יקבלנה", "ממנו", "אבל", "מניחה", "לגת", "הבאה", "ואם", "אמר", "לו", "הפרשתי", "לתוכה", "רביעית", "קדש", "נאמן"]
def paragraph14 : List String := ["כדי", "יין", "וכדי", "שמן"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev trusted5274 : Bool := true

theorem textualCase  :
    ((words.drop 18).take 8 = ["נאמנין", "על", "טהרת", "יין", "ושמן", "כל", "ימות", "השנה"]) ∧
    (trusted5274 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 49).take 8 = ["ואם", "אמר", "לו", "הפרשתי", "לתוכה", "רביעית", "קדש", "נאמן"]) ∧
    (trusted5274 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudeaTrustedYearRound
