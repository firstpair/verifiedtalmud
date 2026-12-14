import VerifiedTalmud.Catalog
/-! 121a:3–5. The Festivals depend on the court’s fixing of the month; the weekly Shabbat does not. Rav Ḥisda reports Rabbi Yoḥanan: the verse means a single expert. Three laymen as the alternative is the standard rule and is assumed here. -/
namespace Talmud.FestivalsAndVowsBeforeExperts
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "מועדי", "ה'", "צריכין", "קידוש", "בית", "דין", "שבת", "בראשית", "אינה", "צריכה", "קידוש", "בית", "דין", "סלקא", "דעתך", "אמינא", "הואיל", "וכתיבי", "גבי", "מועדות", "תיבעי", "קידוש", "בית", "דין", "כמועדות", "קא", "משמע", "לן"]
def paragraph4 : List String := ["מאי", "מועדי", "ה'", "נאמרו", "הפרת", "נדרים", "לא", "נאמרה", "מועדי", "ה'", "צריכין", "מומחין", "הפרת", "נדרים", "אינה", "צריכה", "מומחין"]
def paragraph5 : List String := ["והא", "ראשי", "המטות", "כתיב", "אמר", "רב", "חסדא", "אמר", "רבי", "יוחנן", "ביחיד", "מומחה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev needsCourtSanctification (festival weeklyShabbat : Bool) := festival && !weeklyShabbat
abbrev mayDissolve (expert : Bool) (judges : Nat) : Bool := (expert && decide (judges ≥ 1)) || decide (judges ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 51).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 54).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 11 = ["צריכין", "קידוש", "בית", "דין", "שבת", "בראשית", "אינה", "צריכה", "קידוש", "בית", "דין"]) ∧
    (needsCourtSanctification true false = true ∧ needsCourtSanctification false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 2 = ["ביחיד", "מומחה"]) ∧
    (mayDissolve true 1 = true ∧ mayDissolve false 3 = true ∧ mayDissolve false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalsAndVowsBeforeExperts
