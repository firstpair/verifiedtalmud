import VerifiedTalmud.Catalog
/-! 21b:2–3. Degrees are numbered 1 to 10; the flag marks ordinary food prepared in that purity. Rabbi Ila, who transmits this, is not named because the catalog entry for the Babylonian Rabbi Ila is uncertain. The first flag marks a trace of Torah-level impurity; the second marks the first five degrees. -/
namespace Talmud.TenDegreesOfPurity
open Catalog

def paragraph2 : List String := ["רבי", "אילא", "לטעמיה", "דאמר", "רבי", "אילא", "א\"ר", "חנינא", "בר", "פפא", "עשר", "מעלות", "שנו", "כאן", "חמש", "ראשונות", "בין", "לקדש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקדש", "אחרונות", "לקדש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקדש"]
def paragraph3 : List String := ["מ\"ט", "חמש", "קמייתא", "דאית", "להו", "דררא", "דטומאה", "מדאורייתא", "גזרו", "בהו", "רבנן", "בין", "לקדש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקדש", "בתרייתא", "דלית", "להו", "דררא", "דטומאה", "מדאורייתא", "גזרו", "בהו", "רבנן", "לקדש", "לחולין", "שנעשו", "על", "טהרת", "הקדש", "לא", "גזרו", "בהו", "רבנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev applies (degree : Nat) (forPreparedOrdinary : Bool) : Bool := decide (degree ≤ 5) || !forPreparedOrdinary
abbrev decreedForOrdinary (torahTrace firstFive : Bool) : Bool := torahTrace && firstFive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 9).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 10).take 4 = ["עשר", "מעלות", "שנו", "כאן"]) ∧
    (applies 3 true = true ∧ applies 7 true = false ∧ applies 7 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 36).take 5 = ["דאית", "להו", "דררא", "דטומאה", "מדאורייתא"]) ∧
    (decreedForOrdinary t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TenDegreesOfPurity
