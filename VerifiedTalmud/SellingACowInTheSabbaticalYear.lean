import VerifiedTalmud.Catalog
/-! 15b:2–3. The flag is whether one is commanded to let the animal rest. No such command in the Sabbatical Year; there is one on Shabbat. First flag: one is commanded to rest it; second: the buyer can leave it fallow. A field must rest in the Sabbatical Year, yet Beit Hillel permit its sale since it may be left fallow. -/
namespace Talmud.SellingACowInTheSabbaticalYear
open Catalog

def paragraph2 : List String := ["אמר", "רבה", "מי", "דמי", "התם", "אין", "אדם", "מצווה", "על", "שביתת", "בהמתו", "בשביעית", "הכא", "אדם", "מצווה", "על", "שביתת", "בהמתו", "בשבת"]
def paragraph3 : List String := ["א\"ל", "אביי", "וכל", "היכא", "דאדם", "מצווה", "אסור", "והרי", "שדה", "דאדם", "מצווה", "על", "שביתת", "שדהו", "בשביעית", "ותנן", "בש\"א", "לא", "ימכור", "אדם", "שדה", "ניר", "בשביעית", "וב\"ה", "מתירין", "מפני", "שיכול", "להובירה"]

def words : List String := paragraph2 ++ paragraph3
abbrev maySell (commandedRest canAvoidLabor : Bool) : Bool := !commandedRest || canAvoidLabor
abbrev rabbaRule (commandedRest : Bool) : Bool := !commandedRest

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 8 = ["התם", "אין", "אדם", "מצווה", "על", "שביתת", "בהמתו", "בשביעית"]) ∧
    (rabbaRule false = true ∧ rabbaRule true = false ∧ maySell false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 5 = ["וב\"ה", "מתירין", "מפני", "שיכול", "להובירה"]) ∧
    (maySell true true = true ∧ maySell true false = false ∧ rabbaRule true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellingACowInTheSabbaticalYear
