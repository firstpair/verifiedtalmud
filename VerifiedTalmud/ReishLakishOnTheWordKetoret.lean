import VerifiedTalmud.Catalog
/-! 6b:17. The flag says the verse lists pure frankincense in the middle. Then it too would be doubled with the second mention of spices, giving twelve; as written there are eleven. The first flag says the substance rises as smoke, the second that it is burnt. Reish Lakish derives from the word itself: incense is something that is burnt and rises. -/
namespace Talmud.ReishLakishOnTheWordKetoret
open Catalog

def words : List String := ["אי", "כתביה", "לבונה", "זכה", "במיצעי", "הויין", "תרי", "עשר", "אם", "כן", "נכתוב", "קרא", "לבונה", "זכה", "במיצעי", "וחלבנה", "לבסוף", "ריש", "לקיש", "אמר", "מגופה", "מה", "לשון", "קטרת", "דבר", "שקוטר", "ועולה"]

abbrev ingredients (frankincenseInMiddle : Bool) : Nat := if frankincenseInMiddle then 12 else 11
abbrev isKetoret (rises burnt : Bool) : Bool := rises && burnt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 8 = ["אי", "כתביה", "לבונה", "זכה", "במיצעי", "הויין", "תרי", "עשר"]) ∧
    (ingredients true = 12 ∧ ingredients false = 11) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 10 = ["ריש", "לקיש", "אמר", "מגופה", "מה", "לשון", "קטרת", "דבר", "שקוטר", "ועולה"]) ∧
    (isKetoret r true = r ∧ isKetoret r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReishLakishOnTheWordKetoret
