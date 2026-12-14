import VerifiedTalmud.Catalog
/-! 38a:2–3. The first flag says the view is Rabbi Yoḥanan’s, the second that the substance is a liquid. Nowhere else does the permitted combine with the forbidden to complete a quarter-log, but for the nazirite it does, since the Torah says “steeping”. Rabbi Elazar is rabbi-elazar-b-pedat. Rabbi Yoḥanan includes even foods; Rabbi Elazar only liquids. -/
namespace Talmud.PermittedCombinesWithForbiddenForTheNazirite
open Catalog

def paragraph2 : List String := ["א\"ר", "אבהו", "א\"ר", "אלעזר", "כל", "רביעיות", "שבתורה", "אין", "היתר", "מצטרף", "לאיסור", "חוץ", "מרביעית", "שבנזיר", "שהרי", "אמרה", "תורה", "משרת", "מאי", "איכא", "בין", "ר'", "יוחנן", "לר'", "אלעזר"]
def paragraph3 : List String := ["איכא", "בינייהו", "דר'", "יוחנן", "מרבי", "אפי'", "אוכלין", "ור\"א", "משקין", "אין", "מידי", "אחרינא", "לא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev combines (yochananView isLiquid : Bool) : Bool := yochananView || isLiquid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["א\"ר", "אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["א\"ר", "אלעזר", "כל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 3 = ["בין", "ר'", "יוחנן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 7 = ["חוץ", "מרביעית", "שבנזיר", "שהרי", "אמרה", "תורה", "משרת"]) ∧
    (combines false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 4 = ["משקין", "אין", "מידי", "אחרינא"]) ∧
    (combines false false = false ∧ combines true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PermittedCombinesWithForbiddenForTheNazirite
