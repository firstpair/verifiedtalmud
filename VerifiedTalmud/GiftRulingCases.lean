import VerifiedTalmud.Catalog
/-! 59a:20. Code the giver’s health and the size of the gift each as zero or one. The ruling reported to Rav Mordekhai treats every combination alike. Assume two feet, each on the ground or on the step, with one on the ground as the report says. -/
namespace Talmud.GiftRulingCases
open Catalog

def words : List String := ["אפכוה", "ושדרוה", "לקמיה", "דרב", "מרדכי", "א\"ל", "זילו", "אמרו", "לבר", "מר", "לאו", "הכי", "הוה", "עובדא", "כי", "הוה", "קאי", "מר", "חד", "כרעיה", "אארעא", "וחד", "כרעיה", "אדרגא", "ואמרנא", "ליה", "מתנתו", "מאי", "ואמר", "לן", "מתנתו", "מתנה", "אחת", "מתנת", "שכיב", "מרע", "ואחת", "מתנת", "בריא", "אחת", "מתנה", "מרובה", "ואחת", "מתנה", "מועטת:"]

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 4).take 1 = ["מרדכי"]) else
  false

theorem textualCase (h s : Nat) :
    (inPassage «rav-mordekhai» = true ∧
     (words.drop 32).take 13 = ["אחת", "מתנת", "שכיב", "מרע", "ואחת", "מתנת", "בריא", "אחת", "מתנה", "מרובה", "ואחת", "מתנה", "מועטת:"]) ∧
    (h < 2 → s < 2 → 2*h + s < 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g s : Nat) :
    (inPassage «rav-mordekhai» = true ∧
     (words.drop 18).take 6 = ["חד", "כרעיה", "אארעא", "וחד", "כרעיה", "אדרגא"]) ∧
    (g + s = 2 → g = 1 → s = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GiftRulingCases
