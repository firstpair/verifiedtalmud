import VerifiedTalmud.Catalog
/-! 59b:1–2. Fix the blood remainders in question. Vary whether the inquiry concerns rabbinic liability. Treat Ulla’s ownership reading and the school’s restriction to atonement as independent sufficient grounds. -/
namespace Talmud.BloodAndTwoGroundsForExcludingMisuse
open Catalog

def paragraph1 : List String := ["עד", "כאן", "לא", "פליגי", "אלא", "מדרבנן", "אבל", "מדאורייתא", "אין", "מועלין", "בהן"]
def paragraph2 : List String := ["מנא", "הני", "מילי", "אמר", "עולא", "אמר", "קרא", "(ויקרא", "יז,", "יא)", "לכם", "שלכם", "יהא", "דבי", "רבי", "שמעון", "תנא", "(ויקרא", "יז,", "יא)", "לכפר", "לכפרה", "נתתיו", "ולא", "למעילה"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (rabbinic strict : Bool) := rabbinic && strict
abbrev excludes (yours atonementOnly : Bool) := yours || atonementOnly

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 15).take 1 = ["עולא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 11 = ["עד", "כאן", "לא", "פליגי", "אלא", "מדרבנן", "אבל", "מדאורייתא", "אין", "מועלין", "בהן"]) ∧
    ((liable r true ≠ liable r false) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 4 = ["אמר", "עולא", "אמר", "קרא"] ∧
     (words.drop 21).take 3 = ["לכם", "שלכם", "יהא"] ∧
     (words.drop 24).take 4 = ["דבי", "רבי", "שמעון", "תנא"] ∧
     (words.drop 31).take 5 = ["לכפר", "לכפרה", "נתתיו", "ולא", "למעילה"]) ∧
    (excludes true false = true ∧ excludes false true = true ∧ excludes false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodAndTwoGroundsForExcludingMisuse
