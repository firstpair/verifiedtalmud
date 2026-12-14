import VerifiedTalmud.Catalog
/-! 18b:13–15. The flags mark Rabbi Shimon’s view and that the act is pouring. The Rabbis read the priestly service from the scooping onward, so pouring and mixing are fit by a non-priest. Rabbi Shimon in a baraita is taken as Rabbi Shimon bar Yoḥai. The flags are as before. Rava concludes the mishna does not follow Rabbi Shimon, who reads “the sons of Aaron” to require a priest for pouring. -/
namespace Talmud.PouringByANonPriest
open Catalog

def paragraph13 : List String := ["אמר", "ליה", "רבא", "מכדי", "שאין", "נקמצות", "מהיכא", "איתרבי", "ליציקה", "מנקמצות", "כנקמצות", "מה", "התם", "כשירה", "בזר", "אף", "הכא", "נמי", "כשירה", "בזר", "אלא", "מחוורתא", "מתניתין", "דלא", "כר'", "שמעון"]
def paragraph14 : List String := ["מ\"ט", "דרבנן", "אמר", "קרא", "(ויקרא", "ב,", "א)", "ויצק", "עליה", "שמן", "ונתן", "עליה", "לבונה", "והביאה", "אל", "בני", "אהרן", "הכהן", "וקמץ", "מקמיצה", "ואילך", "מצות", "כהונה", "לימד", "על", "יציקה", "ובלילה", "שכשירה", "בזר"]
def paragraph15 : List String := ["ורבי", "שמעון", "בני", "אהרן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev fitByLayman (shimonView pouring : Bool) : Bool := !(shimonView && pouring)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 55).take 3 = ["ורבי", "שמעון", "בני"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 6 = ["לימד", "על", "יציקה", "ובלילה", "שכשירה", "בזר"]) ∧
    (fitByLayman false p = true ∧ fitByLayman true true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 6 = ["אלא", "מחוורתא", "מתניתין", "דלא", "כר'", "שמעון"]) ∧
    (fitByLayman true true = false ∧ fitByLayman s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PouringByANonPriest
