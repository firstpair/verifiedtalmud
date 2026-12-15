import VerifiedTalmud.Catalog
/-! 13b:1–2. The first flag says she performed ḥalitza (otherwise levirate marriage), the second that the ruling follows Beit Shammai. Beit Shammai disqualify after ḥalitza and qualify after levirate marriage; Beit Hillel the reverse. Exactly when one of the two holds: ḥalitza under Beit Hillel, or levirate marriage under Beit Shammai. Even so the schools intermarried. -/
namespace Talmud.HalitzaDisqualifiesForShammaiYibbumForHillel
open Catalog

def paragraph1 : List String := ["חלצו", "ב\"ש", "פוסלין", "מן", "הכהונה", "ובית", "הלל", "מכשירין", "נתייבמו", "בית", "שמאי", "מכשירין", "ובית", "הלל", "פוסלין"]
def paragraph2 : List String := ["אע\"פ", "שאלו", "אוסרים", "ואלו", "מתירין", "אלו", "פוסלין", "ואלו", "מכשירין", "לא", "נמנעו", "בית", "שמאי", "מלישא", "נשים", "מבית", "הלל", "ולא", "בית", "הלל", "מבית", "שמאי", "כל", "הטהרות", "והטמאות", "שהיו", "אלו", "מטהרים", "ואלו", "מטמאין", "לא", "נמנעו", "עושין", "טהרות", "אלו", "על", "גבי", "אלו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitForPriesthood (performedHalitza shammaiView : Bool) : Bool := xor performedHalitza shammaiView

theorem textualCase  :
    ((words.drop 0).take 15 = ["חלצו", "ב\"ש", "פוסלין", "מן", "הכהונה", "ובית", "הלל", "מכשירין", "נתייבמו", "בית", "שמאי", "מכשירין", "ובית", "הלל", "פוסלין"]) ∧
    (fitForPriesthood true true = false ∧ fitForPriesthood true false = true ∧ fitForPriesthood false true = true ∧ fitForPriesthood false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 20).take 4 = ["אלו", "פוסלין", "ואלו", "מכשירין"]) ∧
    (fitForPriesthood a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HalitzaDisqualifiesForShammaiYibbumForHillel
