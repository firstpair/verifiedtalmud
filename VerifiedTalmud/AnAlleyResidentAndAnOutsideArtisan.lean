import VerifiedTalmud.Catalog
/-! 21b:8–9. Restrict the cases to the listed occupations and distinguish existing residents from outsiders. Identify the adjacent proprietor with an existing neighbor for the comparison made in the reply. -/
namespace Talmud.AnAlleyResidentAndAnOutsideArtisan
open Catalog

def paragraph8 : List String := ["מיתיבי", "עושה", "אדם", "חנות", "בצד", "חנותו", "של", "חבירו", "ומרחץ", "בצד", "מרחצו", "של", "חבירו", "ואינו", "יכול", "למחות", "בידו", "מפני", "שיכול", "לומר", "לו", "אתה", "עושה", "בתוך", "שלך", "ואני", "עושה", "בתוך", "שלי"]
def paragraph9 : List String := ["תנאי", "היא", "דתניא", "כופין", "בני", "מבואות", "זה", "את", "זה", "שלא", "להושיב", "ביניהן", "לא", "חייט", "ולא", "בורסקי", "ולא", "מלמד", "תינוקות", "ולא", "אחד", "מבני", "בעלי", "אומניות", "ולשכנו", "אינו", "כופיהו", "רשב\"ג", "אומר", "אף", "לשכנו", "כופיהו"]

def words : List String := paragraph8 ++ paragraph9
abbrev canBar (strict resident : Bool) := strict || !resident

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 56).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 38).take 7 = ["שלא", "להושיב", "ביניהן", "לא", "חייט", "ולא", "בורסקי"] ∧
     (words.drop 53).take 8 = ["ולשכנו", "אינו", "כופיהו", "רשב\"ג", "אומר", "אף", "לשכנו", "כופיהו"]) ∧
    (canBar true r ≠ canBar false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (strict : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 21).take 8 = ["אתה", "עושה", "בתוך", "שלך", "ואני", "עושה", "בתוך", "שלי"] ∧
     (words.drop 29).take 2 = ["תנאי", "היא"]) ∧
    (canBar strict true = false ↔ strict = false) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> decide

end Talmud.AnAlleyResidentAndAnOutsideArtisan
