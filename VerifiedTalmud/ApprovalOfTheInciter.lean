import VerifiedTalmud.Catalog
/-! 61b:9–10. “Do not approve and do not listen”: if he approved and listened he is liable; the flags mark approval and listening. He is liable for saying yes only when the inciter described the idol’s qualities; the first flag marks that description, the second his assent. -/
namespace Talmud.ApprovalOfTheInciter
open Catalog

def paragraph9 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דכתיב", "לא", "תאבה", "לו", "ולא", "תשמע", "אליו", "הא", "אבה", "ושמע", "חייב"]
def paragraph10 : List String := ["רבא", "אמר", "אידי", "ואידי", "בניסת", "מפי", "אחרים", "הא", "דא\"ל", "כך", "אוכלת", "כך", "שותה", "כך", "מטיבה", "כך", "מריעה", "הא", "דלא", "א\"ל", "כך", "אוכלת", "כך", "שותה", "כו'"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableForSpeech (approved listened : Bool) := approved && listened
abbrev ravaLiable (describedQualities saidYes : Bool) := describedQualities && saidYes

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["אביי", "מנא", "אמינא"]) else
  if p = «rava» then decide ((words.drop 16).take 3 = ["רבא", "אמר", "אידי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 4 = ["הא", "אבה", "ושמע", "חייב"]) ∧
    (liableForSpeech true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["אידי", "ואידי", "בניסת", "מפי", "אחרים"]) ∧
    (ravaLiable false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ApprovalOfTheInciter
