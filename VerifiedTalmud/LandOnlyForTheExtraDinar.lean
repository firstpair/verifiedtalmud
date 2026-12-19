import VerifiedTalmud.Catalog
/-! 91a:1–2. The flag says whether the dinar is land. Movables count for nothing. -/
namespace Talmud.LandOnlyForTheExtraDinar
open Catalog

def paragraph1 : List String := ["והכא", "בדינר", "מקרקעי", "קמיפלגי", "מר", "סבר", "מקרקעי", "אין", "מטלטלי", "לא", "ומר", "סבר", "אפילו", "מטלטלי"]
def paragraph2 : List String := ["ומי", "מצית", "אמרת", "הכי", "והתנן", "ר\"ש", "אומר", "אפי'", "יש", "שם", "נכסים", "שאין", "להם", "אחריות", "אינן", "כלום", "עד", "שיהא", "שם", "נכסים", "שיש", "להן", "אחריות", "יתר", "על", "ב'", "כתובות", "דינר"]

def words : List String := paragraph1 ++ paragraph2
abbrev counts3499 (land : Bool) : Bool := land

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 6 = ["מר", "סבר", "מקרקעי", "אין", "מטלטלי", "לא"]) ∧
    (counts3499 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 11 = ["ר\"ש", "אומר", "אפי'", "יש", "שם", "נכסים", "שאין", "להם", "אחריות", "אינן", "כלום"]) ∧
    (counts3499 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandOnlyForTheExtraDinar
