import VerifiedTalmud.Catalog
/-! 28b:23–24. The flags mark the question of transgressing by adding (rather than fulfilling) and an act within the commandment’s time. Fulfilment needs no intent at any time. Adding within the commandment’s time transgresses without intent; outside its time it transgresses only with intent. -/
namespace Talmud.IntentToFulfillAndToTransgress
open Catalog

def paragraph23 : List String := ["רבא", "אמר", "לצאת", "לא", "בעי", "כוונה", "לעבור", "בעי", "כוונה"]
def paragraph24 : List String := ["והא", "מתן", "דמים", "לרבי", "יהושע", "דלעבור", "ולא", "בעי", "כוונה", "אלא", "אמר", "רבא", "לצאת", "לא", "בעי", "כוונה", "לעבור", "בזמנו", "לא", "בעי", "כוונה", "שלא", "בזמנו", "בעי", "כוונה"]

def words : List String := paragraph23 ++ paragraph24
abbrev needsIntent (toTransgress withinTime : Bool) := toTransgress && !withinTime

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 12).take 2 = ["לרבי", "יהושע"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 2).take 4 = ["לצאת", "לא", "בעי", "כוונה"]) ∧
    (needsIntent false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 9 = ["לעבור", "בזמנו", "לא", "בעי", "כוונה", "שלא", "בזמנו", "בעי", "כוונה"]) ∧
    (needsIntent true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.IntentToFulfillAndToTransgress
