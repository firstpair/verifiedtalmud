import VerifiedTalmud.Catalog
/-! 28a:5–6. When the exiles returned they found no wood in the chamber, and these families donated their own. The prophets stipulated that they donate even when the chamber is full: with the stipulation the answer does not depend on the chamber. -/
namespace Talmud.WoodOfferingEvenWithAFullChamber
open Catalog

def paragraph5 : List String := ["זמן", "עצי", "כהנים", "והעם", "כו'", "ת\"ר", "למה", "הוצרכו", "לומר", "זמן", "עצי", "כהנים", "והעם", "אמרו", "כשעלו", "בני", "הגולה", "לא", "מצאו", "עצים", "בלשכה", "ועמדו", "אלו", "והתנדבו", "משלהם"]
def paragraph6 : List String := ["וכך", "התנו", "נביאים", "שביניהן", "שאפי'", "לשכה", "מלאה", "עצים", "יהיו", "אלו", "מתנדבין", "משלהן", "שנאמר", "(נחמיה", "י,", "לה)", "והגורלות", "הפלנו", "על", "קרבן", "העצים", "הכהנים", "הלוים", "והעם", "להביא", "לבית", "אלהינו", "לבית", "אבותינו", "לעתים", "מזומנים", "שנה", "בשנה", "לבער", "על", "מזבח", "ה'", "אלהינו", "ככתוב", "בתורה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev donate (chamberEmpty prophetsStipulated : Bool) : Bool := chamberEmpty || prophetsStipulated

theorem textualCase  :
    ((words.drop 17).take 8 = ["לא", "מצאו", "עצים", "בלשכה", "ועמדו", "אלו", "והתנדבו", "משלהם"]) ∧
    (donate true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 29).take 8 = ["שאפי'", "לשכה", "מלאה", "עצים", "יהיו", "אלו", "מתנדבין", "משלהן"]) ∧
    (donate c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WoodOfferingEvenWithAFullChamber
