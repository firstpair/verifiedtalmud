import VerifiedTalmud.Catalog
/-! 36b:10–11. The answer limits Rabbi Meir’s stringency to a rabbinic prohibition. Mar Zutra supports Rava from the wording: “send out” implies a bill of divorce, “separate” would not. -/
namespace Talmud.SendOutMeansDivorce
open Catalog

def paragraph10 : List String := ["אי", "נמי", "עד", "כאן", "לא", "קאמר", "רבי", "מאיר", "התם", "אלא", "משום", "דרבנן", "וחכמים", "עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה", "אבל", "הכא", "מדאורייתא", "מפרש", "פרשי", "מינה"]
def paragraph11 : List String := ["אמר", "רבא", "ולדברי", "חכמים", "יוציאה", "בגט", "אמר", "מר", "זוטרא", "דיקא", "נמי", "דקתני", "יוציא", "ולא", "קתני", "יפריש", "ש\"מ"]

def words : List String := paragraph10 ++ paragraph11
abbrev reinforced (rabbinic biblical : Bool) := rabbinic && !biblical
abbrev needsBill (taughtSendOut taughtSeparate : Bool) := taughtSendOut && !taughtSeparate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 2 = ["רבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  if p = «mar-zutra» then decide ((words.drop 32).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 12).take 7 = ["וחכמים", "עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה"]) ∧
    (reinforced true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 36).take 5 = ["דקתני", "יוציא", "ולא", "קתני", "יפריש"]) ∧
    (needsBill true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SendOutMeansDivorce
