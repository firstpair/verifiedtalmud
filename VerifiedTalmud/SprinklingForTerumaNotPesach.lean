import VerifiedTalmud.Catalog
/-! 69a:5–6. The first flag marks sprinkling for the Paschal lamb, the second a rabbinic prohibition. Sprinkling is a rabbinic prohibition and does not override Shabbat. He had taught the rule for sprinkling before eating teruma, which itself does not override Shabbat; for the Paschal lamb his rule that preparations for a mitzva override Shabbat applies. -/
namespace Talmud.SprinklingForTerumaNotPesach
open Catalog

def paragraph5 : List String := ["השיב", "ר\"ע", "ואמר", "הזאה", "תוכיח", "וכו':", "תניא", "אמר", "לו", "ר'", "אליעזר", "עקיבא", "בשחיטה", "השבתני", "בשחיטה", "תהא", "מיתתו", "אמר", "לו", "ר'", "אל", "תכפירני", "בשעת", "הדין", "כך", "מקובלני", "ממך", "הזאה", "שבות", "היא", "ואינה", "דוחה", "את", "השבת"]
def paragraph6 : List String := ["וכי", "מאחר", "דהוא", "אגמרי'", "מאי", "טעמא", "קא", "הדר", "ביה", "אמר", "עולא", "רבי", "אליעזר", "כי", "אגמריה", "הזאה", "דתרומה", "אגמריה", "דתרומה", "גופה", "לא", "דחיא", "שבת"]

def words : List String := paragraph5 ++ paragraph6
abbrev overrides (forPesach shevut : Bool) : Bool := forPesach || !shevut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 11).take 3 = ["עקיבא", "בשחיטה", "השבתני"]) else
  if p = «ulla» then decide ((words.drop 43).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 45).take 4 = ["רבי", "אליעזר", "כי", "אגמריה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 7 = ["הזאה", "שבות", "היא", "ואינה", "דוחה", "את", "השבת"]) ∧
    (overrides false true = false ∧ overrides p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 49).take 3 = ["הזאה", "דתרומה", "אגמריה"]) ∧
    (overrides true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinklingForTerumaNotPesach
