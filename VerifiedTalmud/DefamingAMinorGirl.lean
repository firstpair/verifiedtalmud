import VerifiedTalmud.Catalog
/-! 44b:9–10. The first flag marks a young woman (נערה), the second a minor. Reish Lakish exempts the defamer of a minor, since the verse writes na’ara in full. The flags are as before. Rav Aha bar Abba answers that the verse speaks of stoning, and a minor is not subject to punishment, so a minor is excluded anyway; only a na’ara who is not a minor is in view. -/
namespace Talmud.DefamingAMinorGirl
open Catalog

def paragraph9 : List String := ["אמר", "ריש", "לקיש", "המוציא", "שם", "רע", "על", "הקטנה", "פטור", "שנאמר", "ונתנו", "לאבי", "הנערה", "נערה", "מלא", "דבר", "הכתוב"]
def paragraph10 : List String := ["מתקיף", "לה", "רב", "אחא", "בר", "אבא", "טעמא", "דכתיב", "בה", "הנערה", "הא", "לאו", "הכי", "הוה", "אמינא", "אפילו", "קטנה", "הא", "כתיב", "(דברים", "כב,", "כ)", "ואם", "אמת", "היה", "הדבר", "הזה", "לא", "נמצאו", "בתולים", "לנערה", "והוציאו", "את", "הנערה", "אל", "פתח", "בית", "אביה", "וסקלוה", "וקטנה", "לאו", "בת", "עונשין", "היא"]

def words : List String := paragraph9 ++ paragraph10
abbrev defamerPays (naara minor : Bool) : Bool := naara && !minor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["ריש", "לקיש", "המוציא"]) else
  if p = «rav-aha-b-abba» then decide ((words.drop 19).take 4 = ["רב", "אחא", "בר", "אבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-aha-b-abba» = true ∧
     (words.drop 3).take 6 = ["המוציא", "שם", "רע", "על", "הקטנה", "פטור"]) ∧
    (defamerPays n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-aha-b-abba» = true ∧
     (words.drop 56).take 5 = ["וקטנה", "לאו", "בת", "עונשין", "היא"]) ∧
    (defamerPays true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DefamingAMinorGirl
