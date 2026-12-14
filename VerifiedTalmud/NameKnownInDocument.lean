import VerifiedTalmud.Catalog
/-! 167b:6–7. The first flag is true for a bill of divorce and false for a receipt. The second is true for the man’s name and false for the woman’s. The scholars ask about the name that Rav’s statement does not mention for each document. -/
namespace Talmud.NameKnownInDocument
open Catalog

def paragraph6 : List String := ["גמ׳", "מאי", "ובלבד", "שיהא", "מכירן", "אמר", "רב", "יהודה", "אמר", "רב", "ובלבד", "שיהא", "מכיר", "שם", "האיש", "בגט", "ושם", "האשה", "בשובר"]
def paragraph7 : List String := ["יתיב", "רב", "ספרא", "ורב", "אחא", "בר", "הונא", "ורב", "הונא", "בר", "חיננא", "ויתיב", "אביי", "גבייהו", "ויתבי", "וקמיבעיא", "להו", "שם", "האיש", "בגט", "אין", "שם", "האשה", "לא", "שם", "האשה", "בשובר", "אין", "שם", "האיש", "לא"]

def words : List String := paragraph6 ++ paragraph7
abbrev known (bill man : Bool) := bill == man

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 8).take 3 = ["אמר", "רב", "ובלבד"]) else
  if p = «rav-safra» then decide ((words.drop 21).take 1 = ["ספרא"]) else
  if p = «rav-huna-b-chinana» then decide ((words.drop 27).take 3 = ["הונא", "בר", "חיננא"]) else
  if p = «abaye» then decide ((words.drop 31).take 1 = ["אביי"]) else
  false

theorem textualCase (g m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rav-huna-b-chinana» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 9 = ["ובלבד", "שיהא", "מכיר", "שם", "האיש", "בגט", "ושם", "האשה", "בשובר"]) ∧
    (known g m = true ↔ g = m) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rav-huna-b-chinana» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 36).take 7 = ["שם", "האיש", "בגט", "אין", "שם", "האשה", "לא"]) ∧
    (known true false = false ∧ known false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NameKnownInDocument
