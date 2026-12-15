import VerifiedTalmud.Catalog
/-! 13b:5–6. A blemished offering is still fit for its value; this animal is fit neither for its value nor for itself. The first flag is fitness for value; the second fitness for itself. It is taught that gentiles and shepherds of small cattle are neither raised from a pit nor lowered into one. The first flag is a gentile; the second an act of raising. Rabbi Yona's companion, Rabbi Elai, is left unnamed, as the catalog's entries for that spelling do not settle which Sage he is. -/
namespace Talmud.NeitherForItsValueNorForItself
open Catalog

def paragraph5 : List String := ["וליהוי", "כמטיל", "מום", "בבעל", "מום", "דאע\"ג", "דלא", "חזי", "להקרבה", "אסור", "בעל", "מום", "נהי", "דלא", "חזי", "לגופיה", "לדמי", "חזי", "לאפוקי", "הכא", "דלא", "לדמי", "חזי", "ולא", "לגופיה", "חזי"]
def paragraph6 : List String := ["אשכחיה", "רבי", "יונה", "לרבי", "עילאי", "דקאי", "אפיתחא", "דצור", "א\"ל", "קתני", "בהמה", "תיעקר", "עבד", "מאי", "עבד", "ישראל", "לא", "קא", "מיבעיא", "לי", "כי", "קא", "מיבעיא", "לי", "עבד", "עובד", "כוכבים", "מאי", "א\"ל", "מאי", "קא", "מיבעיא", "לך", "תניא", "העובדי", "כוכבים", "והרועי", "בהמה", "דקה", "לא", "מעלין", "ולא", "מורידין"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayDestroy (fitForValue fitItself : Bool) : Bool := !fitForValue && !fitItself
abbrev rescue (gentile raise : Bool) : Bool := !gentile && raise

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 27).take 2 = ["רבי", "יונה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 20).take 6 = ["דלא", "לדמי", "חזי", "ולא", "לגופיה", "חזי"]) ∧
    (mayDestroy false false = true ∧ mayDestroy true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 65).take 4 = ["לא", "מעלין", "ולא", "מורידין"]) ∧
    (rescue true r = false ∧ rescue false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NeitherForItsValueNorForItself
