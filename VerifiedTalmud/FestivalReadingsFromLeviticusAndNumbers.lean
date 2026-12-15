import VerifiedTalmud.Catalog
/-! 30b:9–10. The first flag says the day is Passover, the second Rosh HaShana. Passover reads the Festivals portion and Rosh HaShana “In the seventh month”, both in Leviticus; Shavuot’s “seven weeks” is in Deuteronomy. The first flag says the day is Hanukkah (the princes, Numbers 7), the second the New Moon (“and on your New Moons”, Numbers 28). Purim reads “And Amalek came” from Exodus. -/
namespace Talmud.FestivalReadingsFromLeviticusAndNumbers
open Catalog

def paragraph9 : List String := ["מתני׳", "בפסח", "קורין", "בפרשת", "מועדות", "של", "תורת", "כהנים", "בעצרת", "(דברים", "טז,", "ט)", "שבעה", "שבועות", "בראש", "השנה", "(ויקרא", "כג,", "כד)", "בחדש", "השביעי", "באחד", "לחדש", "ביוה\"כ", "(ויקרא", "טז,", "א)", "אחרי", "מות", "ביו\"ט", "הראשון", "של", "חג", "קורין", "בפרשת", "מועדות", "שבתורת", "כהנים", "ובשאר", "כל", "ימות", "החג", "בקרבנות", "החג"]
def paragraph10 : List String := ["בחנוכה", "(במדבר", "ז,", "ב)", "בנשיאים", "בפורים", "(שמות", "יז,", "ח)", "ויבא", "עמלק", "בראשי", "חדשים", "(במדבר", "כח,", "יא)", "ובראשי", "חדשיכם", "במעמדות", "במעשה", "בראשית", "בתעניות"]

def words : List String := paragraph9 ++ paragraph10
abbrev fromLeviticus (passover roshHashana : Bool) : Bool := passover || roshHashana
abbrev fromNumbers (hanukkah newMoon : Bool) : Bool := hanukkah || newMoon

theorem textualCase (p r : Bool) :
    ((words.drop 1).take 7 = ["בפסח", "קורין", "בפרשת", "מועדות", "של", "תורת", "כהנים"]) ∧
    (fromLeviticus true r = true ∧ fromLeviticus p true = true ∧ fromLeviticus false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem consequence (n : Bool) :
    ((words.drop 44).take 1 = ["בחנוכה"]) ∧
    (fromNumbers true n = true ∧ fromNumbers false true = true ∧ fromNumbers false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FestivalReadingsFromLeviticusAndNumbers
