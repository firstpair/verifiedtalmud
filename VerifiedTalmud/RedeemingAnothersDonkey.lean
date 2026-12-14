import VerifiedTalmud.Catalog
/-! 11a:11–12. The flag marks redemption by the owner. Rav Sheizvi reports the rule in Rav Huna’s name. The flag marks the view that benefit is permitted, which is Rabbi Shimon’s. The question is asked only on Rabbi Yehuda’s view, which forbids benefit. -/
namespace Talmud.RedeemingAnothersDonkey
open Catalog

def paragraph11 : List String := ["אמר", "רב", "שיזבי", "אמר", "רב", "הונא", "הפודה", "פטר", "חמור", "של", "חבירו", "פדיונו", "פדוי", "איבעיא", "להו", "פדיונו", "לפודה", "או", "דלמא", "פדיונו", "לבעלים"]
def paragraph12 : List String := ["אליבא", "דר\"ש", "לא", "תיבעי", "לך", "כיון", "דאמר", "מותר", "בהנאה", "ממונא", "דבעלים", "הוא", "כי", "תיבעי", "אליבא", "דרבי", "יהודה", "דאמר", "אסור", "בהנאה"]

def words : List String := paragraph11 ++ paragraph12
abbrev valid (_owner : Bool) := true
abbrev stillOpen (benefitAllowed : Bool) := !benefitAllowed

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 2).take 1 = ["שיזבי"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 1 = ["דר\"ש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 1 = ["יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 7 = ["הפודה", "פטר", "חמור", "של", "חבירו", "פדיונו", "פדוי"]) ∧
    (valid o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 5 = ["מותר", "בהנאה", "ממונא", "דבעלים", "הוא"]) ∧
    (stillOpen b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RedeemingAnothersDonkey
