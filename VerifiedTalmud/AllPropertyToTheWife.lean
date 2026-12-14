import VerifiedTalmud.Catalog
/-! 131b:5–6. The first flag marks a recipient from his own household, the second a gift of all his property. With both, she is only a steward for the heirs. The first flag marks the adult son, the second a minor son. Some true means only a steward; none means the question stays open at this point, as it does for the minor son. -/
namespace Talmud.AllPropertyToTheWife
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הכותב", "כל", "נכסיו", "לאשתו", "לא", "עשאה", "אלא", "אפוטרופא"]
def paragraph6 : List String := ["פשיטא", "בנו", "הגדול", "לא", "עשאו", "אלא", "אפוטרופוס", "בנו", "הקטן", "מאי"]

def words : List String := paragraph5 ++ paragraph6
abbrev stewardOnly (toHousehold allProperty : Bool) := toHousehold && allProperty
abbrev known (adultSon minorSon : Bool) : Option Bool := if adultSon then some true else if minorSon then none else some false

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 4 = ["יהודה", "אמר", "שמואל", "הכותב"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 8 = ["הכותב", "כל", "נכסיו", "לאשתו", "לא", "עשאה", "אלא", "אפוטרופא"]) ∧
    (stewardOnly true true = true ∧ stewardOnly t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 6 = ["בנו", "הגדול", "לא", "עשאו", "אלא", "אפוטרופוס"]) ∧
    (known true m = some true ∧ known false true = none) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AllPropertyToTheWife
