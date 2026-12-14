import VerifiedTalmud.Catalog
/-! 107a:4–5. The flags record starving it and feeding it. Feeding it leaves it hungry. She was washing her hair behind a screen. The arrow shot at the bird broke it. -/
namespace Talmud.SmallLimbAndBrokenScreen
open Catalog

def paragraph4 : List String := ["אמר", "רב", "יהודה", "שהפך", "משכבו", "של", "לילה", "למשכבו", "של", "יום", "ונתעלמה", "ממנו", "הלכה", "אבר", "קטן", "יש", "באדם", "משביעו", "רעב", "ומרעיבו", "שבע"]
def paragraph5 : List String := ["(שמואל", "ב", "יא,", "ב)", "ויתהלך", "על", "גג", "בית", "המלך", "וירא", "אשה", "רוחצת", "מעל", "הגג", "והאשה", "טובת", "מראה", "מאד", "בת", "שבע", "הוה", "קא", "חייפא", "רישא", "תותי", "חלתא", "אתא", "שטן", "אידמי", "ליה", "כציפרתא", "פתק", "ביה", "גירא", "פתקה", "לחלתא", "איגליה", "וחזייה"]

def words : List String := paragraph4 ++ paragraph5
abbrev sated (starved fed : Bool) := starved && !fed
abbrev seen (screened screenBroken : Bool) := !screened || screenBroken

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «batsheva3» then decide ((words.drop 39).take 2 = ["בת", "שבע"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «batsheva3» = true ∧
     (words.drop 13).take 8 = ["אבר", "קטן", "יש", "באדם", "משביעו", "רעב", "ומרעיבו", "שבע"]) ∧
    (sated s f = true ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «batsheva3» = true ∧
     (words.drop 52).take 7 = ["פתק", "ביה", "גירא", "פתקה", "לחלתא", "איגליה", "וחזייה"]) ∧
    (seen s b = false ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.SmallLimbAndBrokenScreen
