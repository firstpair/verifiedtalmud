import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 113b:16–17. Rava bar Rabba: it is a silver plow, a luxury, so it is sold, while what is fit and not a luxury is returned. Let the creditor say your needs are not my burden; flags: the objection holds, the item is needed. Abaye answers him. -/
namespace Talmud.SilverPlowAndRavHagasObjection
open Catalog

def paragraph16 : List String := ["ולמאי", "דסליק", "אדעתין", "מעיקרא", "דיהיב", "ליה", "מאי", "דחזי", "ליה", "ומזבנינן", "מאי", "דלא", "חזי", "ליה", "בשלמא", "כר", "וכסת", "חזי", "ליה", "דביני", "ביני", "אלא", "מחרישה", "למאי", "חזיא", "אמר", "רבא", "בר", "רבה", "מחרישה", "דכספא"]
def paragraph17 : List String := ["מתקיף", "לה", "רב", "חגא", "ולימא", "ליה", "לאו", "עלי", "קרמית", "אמר", "ליה", "אביי"]

def words : List String := paragraph16 ++ paragraph17
abbrev returned (fitForHim luxury : Bool) : Bool := fitForHim && !luxury
abbrev mustLeave (hagaObjection needed : Bool) : Bool := needed && !hagaObjection

def inPassage (p : Person) : Bool :=
  if p = «rava-b-rabbah» then decide ((words.drop 26).take 3 = ["רבא", "בר", "רבה"]) else
  if p = «rav-haga» then decide ((words.drop 33).take 2 = ["רב", "חגא"]) else
  if p = «abaye» then decide ((words.drop 42).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava-b-rabbah» = true ∧
     inPassage «rav-haga» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 6 = ["אמר", "רבא", "בר", "רבה", "מחרישה", "דכספא"]) ∧
    (returned false true = false ∧ returned true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava-b-rabbah» = true ∧
     inPassage «rav-haga» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 9 = ["מתקיף", "לה", "רב", "חגא", "ולימא", "ליה", "לאו", "עלי", "קרמית"]) ∧
    (mustLeave true a = false ∧ mustLeave false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SilverPlowAndRavHagasObjection
