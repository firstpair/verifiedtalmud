import VerifiedTalmud.Catalog
/-! 102b:3–5. The first flag marks Rabbi Yosei’s view, the second that the blood was already sprinkled. The first tanna lets the meat be eaten only after sprinkling; Rabbi Yosei even when the blood is still in the cup. Rabbi Yosei of the mishna is rabbi-yose-b-chalafta. Reasons: 1 Rava, following Rabbi Shimon’s principle that blood standing to be sprinkled counts as sprinkled (principle 1, Rabbi Shimon taken as shimon-bar-yochai, the Tanna whose principle this is); 2 the West in the name of Rabbi Yosei bar Ḥanina, that service vessels sanctify disqualified items to be offered. -/
namespace Talmud.BloodInTheCupOfAProvisionalGuiltOffering
open Catalog

def paragraph3 : List String := ["נזרק", "הדם", "הבשר", "יאכל", "ורבי", "יוסי", "אומר", "אפילו", "הדם", "בכוס", "יזרק", "והבשר", "יאכל"]
def paragraph4 : List String := ["ואמר", "רבא", "רבי", "יוסי", "בשיטת", "ר'", "שמעון", "אמר", "דאמר", "כל", "העומד", "לזרוק", "כזרוק", "דמי"]
def paragraph5 : List String := ["מידי", "הוא", "טעמא", "אמרי", "במערבא", "משמיה", "דרבי", "יוסי", "בר", "חנינא", "היינו", "טעמא", "דר'", "יוסי", "דקסבר", "כלי", "שרת", "מקדשין", "את", "הפסולין", "לכתחילה", "ליקרב"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev sprinkled (yoseView alreadySprinkled : Bool) : Bool := alreadySprinkled || yoseView
abbrev reasonGiven (p : Person) : Nat := if p = «rava» then 1 else if p = «rabbi-yose-b-chanina» then 2 else 0
abbrev principleOf (p : Person) : Nat := if p = «shimon-bar-yochai» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 3 = ["ורבי", "יוסי", "אומר"]) else
  if p = «rava» then decide ((words.drop 13).take 2 = ["ואמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 17).take 3 = ["בשיטת", "ר'", "שמעון"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 33).take 4 = ["דרבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (y s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 9 = ["ורבי", "יוסי", "אומר", "אפילו", "הדם", "בכוס", "יזרק", "והבשר", "יאכל"]) ∧
    (sprinkled y s = true ↔ (y = true ∨ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 22).take 5 = ["כל", "העומד", "לזרוק", "כזרוק", "דמי"] ∧
     (words.drop 42).take 7 = ["כלי", "שרת", "מקדשין", "את", "הפסולין", "לכתחילה", "ליקרב"]) ∧
    (reasonGiven «rava» = 1 ∧ reasonGiven «rabbi-yose-b-chanina» = 2 ∧ principleOf «shimon-bar-yochai» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodInTheCupOfAProvisionalGuiltOffering
