import VerifiedTalmud.Catalog
/-! 78b:2–3. The first flag marks a single expert, the second a court of three laymen. The portion on vows does not require an expert; even a court of laymen may release vows. The flags are as before. The phrase teaches that a single expert may release vows, without three laymen. The statement is given in Rav Ḥisda’s name with an alternative attribution to Rabbi Yoḥanan; both are named. -/
namespace Talmud.VowsNeedNoExpertCourt
open Catalog

def paragraph2 : List String := ["מועדי", "ה'", "צריכין", "מומחה", "ואין", "פרשת", "נדרים", "צריכין", "מומחה", "אפי'", "בית", "דין", "הדיוטות"]
def paragraph3 : List String := ["והא", "בפרשת", "נדרים", "ראשי", "המטות", "כתיב", "אמר", "רב", "חסדא", "ואיתימא", "רבי", "יוחנן", "ביחיד", "מומחה"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayNullifyVow (singleExpert threeLaymen : Bool) : Bool := singleExpert || threeLaymen

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 19).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 3 = ["ואיתימא", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["אפי'", "בית", "דין", "הדיוטות"]) ∧
    (mayNullifyVow false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 2 = ["ביחיד", "מומחה"]) ∧
    (mayNullifyVow true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.VowsNeedNoExpertCourt
