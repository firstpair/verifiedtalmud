import VerifiedTalmud.Catalog
/-! 20b:7–8, 20b:9, 20b:10, 20b:11. Index by the order of the clauses. Nested immersion, zones of a vessel, concurrent carrying and clothing occupy the first four places. The concern about weight specifies one explanation for the first. Each item has one position in the expanded list. The sacred procedure puts tying after immersion. Group that precaution with the one against nested immersion when counting both by their common rationale. Removing the separate slot affects only the first group. Include the completed vessel at the end of the first group and aggregation of its contents at the head of the second. The boundary is stable even when the knot clause loses its own slot. For the degree disqualified and the number of hands requiring purification after one is contaminated, the sacred case adds one in each comparison. The restriction on dry food is in the later group. -/
namespace Talmud.StringenciesBeforeTheFinalBath
open Catalog

def paragraph7 : List String := ["מתני׳", "חומר", "בקדש", "מבתרומה", "שמטבילין", "כלים", "בתוך", "כלים", "לתרומה", "אבל", "לא", "לקדש", "אחוריים", "ותוך", "ובית", "הצביטה", "בתרומה", "אבל", "לא", "בקדש"]
def paragraph8 : List String := ["הנושא", "את", "המדרס", "נושא", "את", "התרומה", "אבל", "לא", "את", "הקדש", "בגדי", "אוכלי", "תרומה", "מדרס", "לקדש"]
def paragraph9 : List String := ["לא", "כמדת", "הקדש", "מדת", "התרומה", "שבקדש", "מתיר", "ומנגב", "ומטביל", "ואח\"כ", "קושר", "ובתרומה", "קושר", "ואח\"כ", "מטביל"]
def paragraph10 : List String := ["כלים", "הנגמרים", "בטהרה", "צריכין", "טבילה", "לקדש", "אבל", "לא", "לתרומה", "הכלי", "מצרף", "מה", "שבתוכו", "לקדש", "אבל", "לא", "לתרומה"]
def paragraph11 : List String := ["הרביעי", "בקדש", "פסול", "והשלישי", "בתרומה", "ובתרומה", "אם", "נטמאת", "אחת", "מידיו", "חבירתה", "טהורה", "ובקדש", "מטביל", "שתיהן", "שהיד", "מטמא", "את", "חבירתה", "בקדש", "אבל", "לא", "בתרומה", "אוכלין", "אוכלים", "נגובין", "בידים", "מסואבות", "בתרומה", "אבל", "לא", "בקדש"]
def context21ap2 : List String := ["גמ׳", "בקדש", "מ\"ט", "לא", "א\"ר", "אילא", "מפני", "שכבידו", "של", "כלי", "חוצץ"]
def context21bp2 : List String := ["רבי", "אילא", "לטעמיה", "דאמר", "רבי", "אילא", "א\"ר", "חנינא", "בר", "פפא", "עשר", "מעלות", "שנו", "כאן", "חמש", "ראשונות", "בין", "לקדש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקדש", "אחרונות", "לקדש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקדש"]
def context22ap2 : List String := ["סבר", "לה", "כהא", "דאמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "י\"א", "מעלות", "שנו", "כאן", "שש", "ראשונות", "בין", "לקודש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקודש", "אחרונות", "לקודש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקודש"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

inductive Caution where
  | nested | zones | carrier | clothes | knots | finish | joinFood | fourth | hands | dry | finalBath
  deriving DecidableEq
open Caution
def opening := [nested, zones, carrier, clothes]
def earlier := opening ++ [knots, finish]
def later := [joinFood, fourth, hands, dry, finalBath]
def listed := earlier ++ later
def acts (sacred equivalent : Bool) (c : Caution) := sacred || (equivalent && earlier.contains c)
def bath (sacred dirty : Bool) : Nat := if dirty then if sacred then 2 else 1 else 0
def terminal (sacred : Bool) : Nat := if sacred then 4 else 3

theorem openingGroup :
    ((context21ap2.drop 6).take 5 = ["מפני", "שכבידו", "של", "כלי", "חוצץ"] ∧
     (words.drop 4).take 8 = ["שמטבילין", "כלים", "בתוך", "כלים", "לתרומה", "אבל", "לא", "לקדש"] ∧
     (words.drop 20).take 10 = ["הנושא", "את", "המדרס", "נושא", "את", "התרומה", "אבל", "לא", "את", "הקדש"]) ∧
    (listed.take 4 = [nested, zones, carrier, clothes] ∧ listed.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem orderOfKnots :
    ((context21bp2.drop 10).take 4 = ["עשר", "מעלות", "שנו", "כאן"] ∧
     (context22ap2.drop 9).take 4 = ["י\"א", "מעלות", "שנו", "כאן"] ∧
     (words.drop 40).take 6 = ["שבקדש", "מתיר", "ומנגב", "ומטביל", "ואח\"כ", "קושר"]) ∧
    (listed.length = 11 ∧ (listed.erase knots).length = 10 ∧ (listed.erase knots).drop 5 = later) := by
  refine ⟨by decide, ?_⟩
  decide

theorem division :
    ((context21bp2.drop 10).take 4 = ["עשר", "מעלות", "שנו", "כאן"] ∧
     (context22ap2.drop 9).take 4 = ["י\"א", "מעלות", "שנו", "כאן"] ∧
     (words.drop 50).take 9 = ["כלים", "הנגמרים", "בטהרה", "צריכין", "טבילה", "לקדש", "אבל", "לא", "לתרומה"] ∧
     (words.drop 59).take 4 = ["הכלי", "מצרף", "מה", "שבתוכו"]) ∧
    (earlier.getLast? = some finish ∧ (earlier.erase knots).getLast? = some finish ∧ later.head? = some joinFood) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoChanges (sacred : Bool) :
    ((words.drop 67).take 5 = ["הרביעי", "בקדש", "פסול", "והשלישי", "בתרומה"] ∧
     (words.drop 82).take 8 = ["שהיד", "מטמא", "את", "חבירתה", "בקדש", "אבל", "לא", "בתרומה"] ∧
     (words.drop 90).take 9 = ["אוכלין", "אוכלים", "נגובין", "בידים", "מסואבות", "בתרומה", "אבל", "לא", "בקדש"]) ∧
    (terminal sacred = bath sacred true + 2 ∧ bath sacred false = 0 ∧ acts sacred false dry = sacred) := by
  refine ⟨by decide, ?_⟩
  cases sacred <;> decide

end Talmud.StringenciesBeforeTheFinalBath
