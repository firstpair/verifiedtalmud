import VerifiedTalmud.Catalog
/-! 95a:16–17. The first flag marks the prohibition of the sota to the adulterer, the second that she is a married woman. Rabbi Yoḥanan proposes the sota; forbidden to her husband it would not fit the case. To the adulterer she was a married woman, a severe prohibition. -/
namespace Talmud.SotaForbiddenToTheAdulterer
open Catalog

def paragraph16 : List String := ["אלא", "אמר", "רבי", "יוחנן", "סוטה", "סוטה", "למאן", "אילימא", "לבעל", "בא", "עליה", "בעל", "אסרה", "עליה", "דבועל", "מאי", "איריא", "בא", "עליה", "אפילו", "נתן", "לה", "גט", "ואפילו", "אמר", "אין", "אני", "משקה"]
def paragraph17 : List String := ["אלא", "סוטה", "לבועל", "האי", "איסור", "קל", "הוא", "איסור", "חמור", "הוא", "דהיינו", "אשת", "איש"]

def words : List String := paragraph16 ++ paragraph17
abbrev lightProhibition (toAdulterer marriedWoman : Bool) : Bool := toAdulterer && !marriedWoman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["אלא", "אמר", "רבי", "יוחנן", "סוטה"]) ∧
    (lightProhibition false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 10 = ["האי", "איסור", "קל", "הוא", "איסור", "חמור", "הוא", "דהיינו", "אשת", "איש"]) ∧
    (lightProhibition true true = false ∧ lightProhibition true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SotaForbiddenToTheAdulterer
