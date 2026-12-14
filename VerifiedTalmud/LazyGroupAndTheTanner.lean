import VerifiedTalmud.Catalog
/-! 65a:2–3. The first flag marks the third group, the second that its members hurried to be in an earlier group; they should have hurried even though some group had to be last. The first flag marks a craft the world needs, the second a pleasant one; the perfumer and the tanner are both needed, but only the perfumer’s craft is pleasant. -/
namespace Talmud.LazyGroupAndTheTanner
open Catalog

def paragraph2 : List String := ["יצתה", "כת", "ראשונה", "וכו':", "תנא", "היא", "נקראת", "כת", "עצלנית", "והא", "לא", "סגי", "דלאו", "הכי", "מאי", "הוי", "להו", "למיעבד"]
def paragraph3 : List String := ["אפ\"ה", "איבעי", "להו", "לזרוזי", "נפשייהו", "כדתני'", "רבי", "אומר", "אי", "אפשר", "לעולם", "בלא", "בסם", "ובלא", "בורסי", "אשרי", "מי", "שאומנתו", "בסם", "אוי", "לו", "מי", "שאומנתו", "בורסי", "ואי", "אפשר", "לעולם", "בלא", "זכרים", "ובלא", "נקבות", "אשרי", "מי", "שבניו", "זכרים", "אוי", "לו", "מי", "שבניו", "נקבות:"]

def words : List String := paragraph2 ++ paragraph3
abbrev lazyGroup (third hurried : Bool) := third && !hurried
abbrev fortunate (needed pleasant : Bool) := needed && pleasant

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 24).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 4 = ["היא", "נקראת", "כת", "עצלנית"]) ∧
    (lazyGroup true false = true ∧ lazyGroup true true = false ∧ lazyGroup false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 9 = ["אשרי", "מי", "שאומנתו", "בסם", "אוי", "לו", "מי", "שאומנתו", "בורסי"]) ∧
    (fortunate true true = true ∧ fortunate true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LazyGroupAndTheTanner
