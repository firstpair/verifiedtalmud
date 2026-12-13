import VerifiedTalmud.Catalog
/-! 79b:18. The inputs represent mutually exclusive classes of prohibitions in the school tradition, not overlapping charges. -/
namespace Talmud.ForbiddenUnionDistinction
open Catalog

def words : List String := ["אלא", "אמר", "רב", "יוסף", "האי", "תנא", "הך", "תנא", "דבי", "רבי", "עקיבא", "היא", "דאמר", "מחייבי", "לאוין", "דשאר", "הוי", "ממזר", "מחייבי", "לאוין", "גרידי", "לא", "הוי", "ממזר"]

def named (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 2 = ["רבי", "עקיבא"]) else
  false
def included (kinship ordinary : Bool) := kinship && !ordinary

theorem separate (k o : Bool) :
    named «rav-yosef-b-chiyya» = true ∧
    named «rabbi-akiva» = true ∧
    (words.drop 13).take 5 = ["מחייבי", "לאוין", "דשאר", "הוי", "ממזר"] ∧
    (k ≠ o → (included k o = true ↔ k = true)) := by
  cases k <;> cases o <;> decide

theorem broader (k o : Bool) :
    named «rav-yosef-b-chiyya» = true ∧
    named «rabbi-akiva» = true ∧
    (words.drop 18).take 6 = ["מחייבי", "לאוין", "גרידי", "לא", "הוי", "ממזר"] ∧
    (k ≠ o → (included k o ≠ (k || o) ↔ o = true)) := by
  cases k <;> cases o <;> decide

end Talmud.ForbiddenUnionDistinction
