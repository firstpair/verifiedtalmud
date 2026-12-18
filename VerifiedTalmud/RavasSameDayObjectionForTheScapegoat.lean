import VerifiedTalmud.Catalog
/-! 64a:1–2. The same-day condition refers to the mother and offspring. Assume the classification in the western reply. Age alone then fails to establish eligibility. Compare the objection with the reply treating the rite as slaughter for this purpose. If the age threshold already fails the extra classification makes no difference. -/
namespace Talmud.RavasSameDayObjectionForTheScapegoat
open Catalog

def paragraph1 : List String := ["רבא", "אמר", "כגון", "שהיה", "לו", "חולה", "בתוך", "ביתו", "ושחט", "אמו", "ביום", "הכפורים"]
def paragraph2 : List String := ["וכי", "האי", "גוונא", "מי", "אסיר", "(ויקרא", "כב,", "כח)", "לא", "תשחטו", "אמר", "רחמנא", "והא", "לאו", "שחיטה", "היא", "הא", "אמרי", "במערבא", "דחייתו", "לצוק", "זו", "היא", "שחיטתו"]

def words : List String := paragraph1 ++ paragraph2
abbrev blocked1420 (oldEnough sameDay equivalent : Bool) := !oldEnough || (sameDay && equivalent)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 12 = ["רבא", "אמר", "כגון", "שהיה", "לו", "חולה", "בתוך", "ביתו", "ושחט", "אמו", "ביום", "הכפורים"]) ∧
    (blocked1420 true s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["והא", "לאו", "שחיטה", "היא"] ∧
     (words.drop 28).take 8 = ["הא", "אמרי", "במערבא", "דחייתו", "לצוק", "זו", "היא", "שחיטתו"]) ∧
    (blocked1420 a s true ≠ blocked1420 a s false ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.RavasSameDayObjectionForTheScapegoat
