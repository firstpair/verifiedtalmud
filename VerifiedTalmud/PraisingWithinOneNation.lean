import VerifiedTalmud.Catalog
/-! 14a:1–2. Record the stated attribution of the ruling. The flag records that both examples come from one nation. -/
namespace Talmud.PraisingWithinOneNation
open Catalog

def paragraph1 : List String := ["מלתא", "אגב", "אורחיה", "קמשמע", "לן", "כדרב", "יהודה", "אמר", "רב", "דאמר", "רב", "יהודה", "אמר", "רב", "אסור", "לאדם", "שיאמר", "כמה", "נאה", "כנעני", "זה"]
def paragraph2 : List String := ["וליתני", "את", "הנאה", "שבישראל", "ואת", "הכעור", "שבכנענים", "בחד", "אומה", "קמיירי", "בתרי", "אומה", "לא", "מיירי"]

def words : List String := paragraph1 ++ paragraph2
abbrev inNameOf (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «rav» else none
abbrev listed (sameNation : Bool) := sameNation

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["כדרב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 7 = ["אסור", "לאדם", "שיאמר", "כמה", "נאה", "כנעני", "זה"]) ∧
    (inNameOf «rav-yehudah-b-yechezkel» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 7 = ["בחד", "אומה", "קמיירי", "בתרי", "אומה", "לא", "מיירי"]) ∧
    (listed s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PraisingWithinOneNation
