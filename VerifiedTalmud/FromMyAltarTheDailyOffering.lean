import VerifiedTalmud.Catalog
/-! 36a:3–4. First flag: individual vow and gift offerings are brought on a Festival; second: “from My altar” means the daily offering. Rava says the inference fails on the first view. “My altar” is the offering designated to Me, the daily offering, so the inference fails on every view. -/
namespace Talmud.FromMyAltarTheDailyOffering
open Catalog

def paragraph3 : List String := ["אלא", "אמר", "רבא", "לא", "מיבעיא", "למ\"ד", "נדרים", "ונדבות", "קריבין", "ביום", "טוב", "דהא", "לא", "מתקיים", "מעם", "מזבחי", "כלל"]
def paragraph4 : List String := ["אלא", "אפילו", "למאן", "דאמר", "נדרים", "ונדבות", "אין", "קריבין", "ביום", "טוב", "הכתיב", "מעם", "מזבחי", "מזבחי", "המיוחד", "לי", "ומאי", "נינהו", "תמיד", "ואמר", "רחמנא", "(שמות", "כא,", "יד)", "מעם", "מזבחי", "תקחנו", "למות:"]

def words : List String := paragraph3 ++ paragraph4
abbrev inferenceStands (vowsOnFestival altarMeansTamid : Bool) : Bool := !vowsOnFestival && !altarMeansTamid

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["דהא", "לא", "מתקיים", "מעם", "מזבחי", "כלל"]) ∧
    (inferenceStands true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 6 = ["מזבחי", "המיוחד", "לי", "ומאי", "נינהו", "תמיד"]) ∧
    (inferenceStands v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.FromMyAltarTheDailyOffering
