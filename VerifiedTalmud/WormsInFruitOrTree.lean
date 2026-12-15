import VerifiedTalmud.Catalog
/-! 67b:3–4. The first flag marks the second reading, the second fruit still attached to the ground, the third a worm in the tree itself rather than the fruit. On the first reading worms in attached fruit are forbidden and in detached fruit permitted. The flags are as above. Both speak of attached growth: worms in the fruit are permitted, those in the tree itself (the roots of olives and vines) forbidden. -/
namespace Talmud.WormsInFruitOrTree
open Catalog

def paragraph3 : List String := ["מאי", "לאו", "אידי", "ואידי", "בפירא", "והא", "באביה", "והא", "שלא", "באביה"]
def paragraph4 : List String := ["לא", "אידי", "ואידי", "באביה", "ולא", "קשיא", "הא", "בפירא", "הא", "באילנא", "גופא"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbiddenWorm (secondReading attached inTree : Bool) : Bool := if secondReading then inTree else attached

theorem textualCase (a t : Bool) :
    ((words.drop 5).take 5 = ["והא", "באביה", "והא", "שלא", "באביה"]) ∧
    (forbiddenWorm false a t = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (a t : Bool) :
    ((words.drop 16).take 5 = ["הא", "בפירא", "הא", "באילנא", "גופא"]) ∧
    (forbiddenWorm true a t = t) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.WormsInFruitOrTree
