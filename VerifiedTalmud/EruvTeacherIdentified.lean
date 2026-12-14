import VerifiedTalmud.Catalog
/-! 79a:3–4. Record the single name in his answer. The first flag marks a Shabbat prohibition, the second a valuable object such as a purse. -/
namespace Talmud.EruvTeacherIdentified
open Catalog

def paragraph3 : List String := ["אלא", "אמר", "רב", "אסי", "מאן", "תנא", "עירובין", "רבי", "יוסי", "היא"]
def paragraph4 : List String := ["רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "טומאה", "אשבת", "קרמית", "הנח", "איסור", "שבת", "דאפילו", "ארנקי", "נמי", "מבטל", "איניש"]

def words : List String := paragraph3 ++ paragraph4
abbrev taught (p : Person) : Bool := decide (p = «rabbi-yose-b-chalafta»)
abbrev nullifies (shabbat valuable : Bool) := shabbat || !valuable

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 2).take 2 = ["רב", "אסי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 2 = ["רבי", "יוסי"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 11).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 4).take 6 = ["מאן", "תנא", "עירובין", "רבי", "יוסי", "היא"]) ∧
    (taught «rabbi-yose-b-chalafta» = true ∧ ∀ p : Person, taught p = true → p = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

theorem consequence (v : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 16).take 3 = ["טומאה", "אשבת", "קרמית"] ∧
     (words.drop 22).take 5 = ["דאפילו", "ארנקי", "נמי", "מבטל", "איניש"]) ∧
    (nullifies true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.EruvTeacherIdentified
